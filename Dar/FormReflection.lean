module

public import Dar.FormPairing

@[expose] public section

/-!
# Reflection in a boundary chart

An average with the reflected output preserves parity without any
assumption of radial symmetry on the mollifier. Odd components then
vanish on the reflecting hyperplane. In a paired derivative the
average disappears when the coefficient has the appropriate parity.
-/

open Filter MeasureTheory
open scoped NNReal ENNReal Topology ContDiff

namespace Dar.Forms.Kernel

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : E ≃L[ℝ] E) (σ : ℝ) {u b : E → ℝ}

def project (u : E → ℝ) (x : E) : ℝ := (2 : ℝ)⁻¹ * (u x + σ * u (R x))

theorem project_parity (hR : Function.Involutive R) (hs : σ * σ = 1) (u : E → ℝ) (x : E) :
    project R σ u (R x) = σ * project R σ u x := by
  unfold project
  rw [hR x]
  linear_combination -u (R x) / 2 * hs

theorem project_odd_fixed (u : E → ℝ) (x : E) (hx : R x = x) :
    project R (-1) u x = 0 := by simp [project,hx]

theorem project_contDiff {k : ℕ∞} (hu : ContDiff ℝ k u) :
    ContDiff ℝ k (project R σ u) := by unfold project; fun_prop

theorem project_derivative (hu : Differentiable ℝ u) {v : E} {τ : ℝ} (hv : R v = τ • v)
    (x : E) : fderiv ℝ (project R σ u) x v =
      (2 : ℝ)⁻¹ * (fderiv ℝ u x v + σ * τ * fderiv ℝ u (R x) v) := by
  have h := ((hu x).hasFDerivAt.add
    (((hu (R x)).hasFDerivAt.comp x R.hasFDerivAt).const_mul σ)).const_mul (2 : ℝ)⁻¹
  simp only [Pi.add_apply,Function.comp_apply] at h
  unfold project
  rw [h.fderiv]
  simp [hv,mul_assoc,mul_add]

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  (hμ : MeasurePreserving R μ μ)

include hμ in
theorem project_pair (hu : Differentiable ℝ u) {v : E} {τ : ℝ} (hv : R v = τ • v)
    (hb : ∀ x, b (R x) = σ * τ * b x) (hi : Integrable (fun x => fderiv ℝ u x v * b x) μ) :
    (∫ x, fderiv ℝ (project R σ u) x v * b x ∂μ) = ∫ x, fderiv ℝ u x v * b x ∂μ := by
  let a := fun x => fderiv ℝ u x v * b x
  have he (x : E) : fderiv ℝ (project R σ u) x v * b x =
      (2 : ℝ)⁻¹ * (a x + a (R x)) := by
    unfold a
    rw [project_derivative R σ hu hv,hb]
    ring
  simp_rw [he]
  have hi' : Integrable (fun x => a (R x)) μ := hμ.integrable_comp_of_integrable hi
  rw [integral_const_mul,integral_add (show Integrable a μ from hi) hi',
    hμ.integral_comp R.toHomeomorph.measurableEmbedding a]
  unfold a
  ring

include hμ in
omit [BorelSpace E] in
theorem project_bound {p : ℝ≥0∞} (hp : 1 ≤ p) (hσ : |σ| = 1)
    (hu : AEStronglyMeasurable u μ) : eLpNorm (project R σ u) p μ ≤ eLpNorm u p μ := by
  change eLpNorm ((2 : ℝ)⁻¹ • (u + σ • (u ∘ R))) p μ ≤ _
  rw [eLpNorm_const_smul]
  refine (mul_le_mul_of_nonneg_left (eLpNorm_add_le hp) (by simp)).trans ?_
  rw [eLpNorm_const_smul,eLpNorm_comp_measurePreserving hu hμ,
    show ‖σ‖ₑ = ENNReal.ofReal 1 by rw [Real.eNorm_eq_ofReal_abs,hσ],ENNReal.ofReal_one,one_mul,← two_mul,← mul_assoc]
  rw [show ‖(2 : ℝ)⁻¹‖ₑ = (2 : ℝ≥0∞)⁻¹ by
    rw [Real.eNorm_of_nonneg (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num,ENNReal.inv_mul_cancel (by norm_num) (by finiteness),one_mul]

include hμ in
omit [BorelSpace E] in
theorem project_limit {p : ℝ≥0∞} (hp : 1 ≤ p) (hσ : |σ| = 1)
    (hu : ∀ x, σ * u (R x) = u x) {seq : ℕ → E → ℝ}
    (hm : ∀ i, AEStronglyMeasurable (seq i - u) μ)
    (h : Tendsto (fun i => eLpNorm (seq i - u) p μ) atTop (𝓝 0)) :
    Tendsto (fun i => eLpNorm (project R σ (seq i) - u) p μ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) fun i => ?_
  have he : project R σ (seq i) - u = project R σ (seq i - u) := by
    funext x
    simp only [project,Pi.sub_apply,mul_sub,hu]
    ring
  rw [he]
  exact project_bound R σ hμ hp hσ (hm i)

variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [HasContDiffBump E]
    {g y f : E → ℝ} {K : ℝ≥0}

theorem mollify_smooth (φ : ContDiffBump (0 : E)) {r : ℝ} (hr : 0 < r)
    (hg : LocallyIntegrable g μ) : ContDiff ℝ ∞ (mollify μ φ hr g) :=
  (rescale φ hr).hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (rescale φ hr).contDiff_normed hg

include hμ in
theorem reflected_tendsto (φ : ContDiffBump (0 : E))
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (ht : Tendsto r atTop atTop)
    (hσ : |σ| = 1) (hg : MemLp g 2 μ) (he : ∀ x, σ * g (R x) = g x) :
    Tendsto (fun i => eLpNorm (project R σ (mollify μ φ (hr i) g) - g) 2 μ) atTop (𝓝 0) := by
  refine project_limit R σ hμ (by norm_num) hσ he ?_
    (mollify_tendsto μ φ hr ht ENNReal.ofNat_ne_top hg)
  intro i
  exact (mollify_smooth φ (hr i) (hg.locallyIntegrable (by norm_num))).continuous
    |>.aestronglyMeasurable.sub hg.aestronglyMeasurable

include hμ in
theorem reflected_commutator (φ : ContDiffBump (0 : E)) {r : ℝ} (hr : 0 < r)
    {v : E} {τ σ' : ℝ} (hv : R v = τ • v)
    (hfyR : ∀ x, f (R x) * y (R x) = σ * τ * (f x * y x))
    (hfgR : ∀ x, f (R x) * g (R x) = σ' * τ * (f x * g x))
    (hf : LipschitzWith K f)
    (hg : MemLp g 2 μ) (hy : MemLp y 2 μ)
    (hg' : Integrable g μ) (hy' : Integrable y μ)
    (hfg : Integrable (fun x => f x * g x) μ)
    (hfy : Integrable (fun x => f x * y x) μ) :
    |(∫ x, fderiv ℝ (project R σ (mollify μ φ hr g)) x v * (f x * y x) ∂μ) +
      (∫ x, fderiv ℝ (project R σ' (mollify μ φ hr y)) x v * (f x * g x) ∂μ)| ≤
      (K : ℝ) * (moment μ (φ.normed μ) v).toReal *
        (eLpNorm g 2 μ).toReal * (eLpNorm y 2 μ).toReal := by
  rw [project_pair R σ hμ (b := fun x => f x * y x)
    ((mollify_smooth φ hr hg'.locallyIntegrable).differentiable (by simp)) hv hfyR
    (skew_diffSmooth μ φ hr v hg' hfy).1,
    project_pair R σ' hμ (b := fun x => f x * g x)
    ((mollify_smooth φ hr hy'.locallyIntegrable).differentiable (by simp)) hv hfgR
    (skew_diffSmooth μ φ hr v hy' hfg).1]
  exact paired_commutator μ φ hr v hf hg hy hg' hy' hfg hfy

end

end Dar.Forms.Kernel
