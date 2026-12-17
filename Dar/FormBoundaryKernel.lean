module

public import Dar.FormHalfspace

@[expose] public section

/-!
# The commutator on a closed half-space

On the reflected double, each squared norm and each paired derivative
has twice its value on the half-space. Thus the constant in the
commutator estimate is unchanged at a boundary chart.
-/

open MeasureTheory Set Filter
open scoped RealInnerProductSpace NNReal Topology ContDiff

namespace Dar.Forms.Halfspace

noncomputable section

open Kernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (e : E)

def side : Set E := {x | 0 ≤ ⟪e,x⟫}

variable {v : E} {τ σ σ' : ℝ} {f g y b u : E → ℝ} {K : ℝ≥0}

omit [BorelSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private theorem square_integral {μ : Measure E} (hg : MemLp g 2 μ) :
    (eLpNorm g 2 μ).toReal ^ 2 = ∫ x, g x ^ 2 ∂μ := by
  rw [← Lp.norm_toLp g hg,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx,Real.inner_apply,pow_two]

theorem norm_double (he : e ≠ 0) (hg : MemLp g 2 volume) (hs : σ * σ = 1)
    (hp : ∀ x, g (mirror e x) = σ * g x) :
    (eLpNorm g 2 volume).toReal =
      Real.sqrt 2 * (eLpNorm g 2 (volume.restrict (side e))).toReal := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by norm_num),square_integral hg,
    square_integral (hg.restrict _)]
  apply integral_even e he hg.integrable_sq
  intro x
  rw [hp,mul_pow,pow_two σ,hs,one_mul]

theorem half_pair (he : e ≠ 0) (hu : Differentiable ℝ u) (hv : mirror e v = τ • v)
    (hb : ∀ x, b (mirror e x) = σ * τ * b x)
    (hi : Integrable (fun x => fderiv ℝ u x v * b x)) :
    (∫ x, fderiv ℝ u x v * b x) =
      2 * ∫ x in side e,
        fderiv ℝ (project (mirror e).toContinuousLinearEquiv σ u) x v * b x := by
  let R := (mirror e).toContinuousLinearEquiv
  let a := fun x => fderiv ℝ u x v * b x
  have hm : MeasurePreserving R volume volume := (mirror e).measurePreserving
  have hv' : R v = τ • v := hv
  have hd (x : E) : fderiv ℝ (project R σ u) x v * b x =
      (2 : ℝ)⁻¹ * (a x + a (R x)) := by
    unfold a
    rw [project_derivative R σ hu hv',show b (R x) = σ * τ * b x from hb x]
    ring
  rw [← project_pair R σ hm hu hv' hb hi]
  apply integral_even e he
  · simp_rw [hd]
    exact (hi.add (hm.integrable_comp_of_integrable hi)).const_mul _
  · intro x
    rw [hd,hd,show R (mirror e x) = x from Submodule.reflection_reflection _ _,add_comm]
    rfl

/-- A reflected mollifier for one component of a form. -/
def smooth (σ : ℝ) (φ : ContDiffBump (0 : E)) {r : ℝ} (hr : 0 < r)
    (g : E → ℝ) : E → ℝ :=
  project (mirror e).toContinuousLinearEquiv σ (mollify volume φ hr g)

theorem odd_boundary (φ : ContDiffBump (0 : E)) {r : ℝ} (hr : 0 < r)
    (g : E → ℝ) (x : E) (hx : ⟪e,x⟫ = 0) : smooth e (-1) φ hr g x = 0 :=
  project_odd_fixed _ _ _ (fixed e hx)

theorem smooth_contDiff (φ : ContDiffBump (0 : E)) {r : ℝ} (hr : 0 < r)
    (hg : MemLp g 2 volume) : ContDiff ℝ ∞ (smooth e σ φ hr g) :=
  project_contDiff _ _ (mollify_smooth φ hr (hg.locallyIntegrable (by norm_num)))

theorem smooth_tendsto (φ : ContDiffBump (0 : E)) {r : ℕ → ℝ}
    (hr : ∀ i, 0 < r i) (ht : Tendsto r atTop atTop) (hs : σ * σ = 1)
    (hg : MemLp g 2 volume) (hp : ∀ x, g (mirror e x) = σ * g x) :
    Tendsto (fun i => eLpNorm (smooth e σ φ (hr i) g - g) 2 (volume.restrict (side e)))
      atTop (𝓝 0) := by
  have hs' : |σ| = 1 := by
    rw [← Real.sqrt_sq_eq_abs,pow_two,hs,Real.sqrt_one]
  have he (x : E) : σ * g (mirror e x) = g x := by rw [hp,← mul_assoc,hs,one_mul]
  have h := reflected_tendsto (mirror e).toContinuousLinearEquiv σ
    (mirror e).measurePreserving φ hr ht hs' hg he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) fun _ => eLpNorm_restrict_le _ _ _ _

theorem half_commutator (he : e ≠ 0) (φ : ContDiffBump (0 : E)) {r : ℝ} (hr : 0 < r)
    (hv : mirror e v = τ • v) (hs : σ * σ = 1) (hs' : σ' * σ' = 1)
    (hgR : ∀ x, g (mirror e x) = σ * g x)
    (hyR : ∀ x, y (mirror e x) = σ' * y x)
    (hfR : ∀ x, f (mirror e x) = σ * σ' * τ * f x)
    (hf : LipschitzWith K f)
    (hg : MemLp g 2 volume) (hy : MemLp y 2 volume)
    (hg' : Integrable g) (hy' : Integrable y)
    (hfg : Integrable (fun x => f x * g x))
    (hfy : Integrable (fun x => f x * y x)) :
    |(∫ x in side e, fderiv ℝ (smooth e σ φ hr g) x v * (f x * y x)) +
      (∫ x in side e, fderiv ℝ (smooth e σ' φ hr y) x v * (f x * g x))| ≤
      (K : ℝ) * (moment volume (φ.normed volume) v).toReal *
        (eLpNorm g 2 (volume.restrict (side e))).toReal *
        (eLpNorm y 2 (volume.restrict (side e))).toReal := by
  have hfyR (x : E) : f (mirror e x) * y (mirror e x) = σ * τ * (f x * y x) := by
    rw [hfR,hyR]
    linear_combination σ * τ * f x * y x * hs'
  have hfgR (x : E) : f (mirror e x) * g (mirror e x) = σ' * τ * (f x * g x) := by
    rw [hfR,hgR]
    linear_combination σ' * τ * f x * g x * hs
  have h := paired_commutator volume φ hr v hf hg hy hg' hy' hfg hfy
  unfold diffSmooth at h
  rw [half_pair e he (b := fun x => f x * y x)
      ((mollify_smooth φ hr hg'.locallyIntegrable).differentiable (by simp))
      hv hfyR (skew_diffSmooth volume φ hr v hg' hfy).1,
    half_pair e he (b := fun x => f x * g x)
      ((mollify_smooth φ hr hy'.locallyIntegrable).differentiable (by simp))
      hv hfgR (skew_diffSmooth volume φ hr v hy' hfg).1,
    norm_double e he hg hs hgR,norm_double e he hy hs' hyR,← mul_add,
    abs_mul,abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at h
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 by norm_num)).mp
  refine h.trans_eq ?_
  have hsqrt := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  generalize (moment volume (φ.normed volume) v).toReal = M
  generalize (eLpNorm g 2 (volume.restrict (side e))).toReal = A
  generalize (eLpNorm y 2 (volume.restrict (side e))).toReal = B
  linear_combination (K : ℝ) * M * A * B * hsqrt

end

end Dar.Forms.Halfspace
