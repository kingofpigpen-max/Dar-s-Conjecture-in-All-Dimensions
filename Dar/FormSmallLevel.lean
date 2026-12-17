module

public import Dar.FormShapeFamily

@[expose] public section

/-!
# Uniform small levels

At a regular point of the zero level the quadratic form of the
shape operator is strictly positive on the unit sphere. Compactness
first in the direction and then in the point and the deformation
parameter gives one threshold for the chart.
-/

open Module ContinuousLinearMap Filter Metric
open NormedSpace (normalize norm_smul_normalize norm_normalize)
open scoped RealInnerProductSpace Topology

namespace Dar.Forms.Projective

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F f a : V → ℝ} {B : ℝ → V → ℝ} {p : ℝ × V}

theorem regular_shape_near (he : F = a * f) (ha : DifferentiableAt ℝ a p.2)
    (hax : 0 < a p.2) (hF : ContDiffAt ℝ 1 F p.2) (hf : ContDiffAt ℝ 2 f p.2)
    (hB : ContDiffAt ℝ 3 (Function.uncurry B) p)
    (hp : ∀ v : V, v ≠ 0 → 0 < ⟪hessian (B p.1) p.2 v,v⟫)
    (hx : f p.2 = 0) (hr : fderiv ℝ f p.2 ≠ 0) :
    ∀ᶠ q in 𝓝 p, fderiv ℝ f q.2 ≠ 0 ∧ ∀ v : V, 0 ≤ shapeValue F (B q.1) f q.2 v := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).continuousAt.comp
    (continuousAt_snd (p := p))
  have hh : ∀ᶠ q in 𝓝 p, ∀ v ∈ sphere (0 : V) 1, 0 < shapeValue F (B q.1) f q.2 v := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro v hv
    have hv' : v ≠ 0 := norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hv).symm ▸ one_ne_zero)
    exact (shapeValue_family hB hF hf hp v).eventually (lt_mem_nhds
      (shapeValue_zero_level he ha (hf.differentiableAt (by simp)) hax hx hp hr hv'))
  filter_upwards [hd.eventually_ne hr,hh] with q hq hs
  refine ⟨hq,fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv,shapeValue]
  have h := (hs (normalize v) (mem_sphere_zero_iff_norm.mpr (norm_normalize hv))).le
  have hz : 0 ≤ shapeValue F (B q.1) f q.2 (‖v‖ • normalize v) := by
    rw [shapeValue,map_smul,map_smul,real_inner_smul_left,real_inner_smul_right]
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) h)
  rwa [norm_smul_normalize] at hz

/-- A compact set of parameter-point pairs may be used, so a single
threshold works for the full path of support functions. -/
theorem uniform_regular_shape {K : Set (ℝ × V)} (hK : IsCompact K)
    (he : F = a * f) (ha : ∀ p ∈ K, DifferentiableAt ℝ a p.2)
    (hax : ∀ p ∈ K, 0 < a p.2) (hF : ∀ p ∈ K, ContDiffAt ℝ 1 F p.2)
    (hf : ∀ p ∈ K, ContDiffAt ℝ 2 f p.2)
    (hB : ∀ p ∈ K, ContDiffAt ℝ 3 (Function.uncurry B) p)
    (hp : ∀ p ∈ K, ∀ v : V, v ≠ 0 → 0 < ⟪hessian (B p.1) p.2 v,v⟫)
    (hr : ∀ p ∈ K, f p.2 = 0 → fderiv ℝ f p.2 ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ p ∈ K, f p.2 = t →
      fderiv ℝ f p.2 ≠ 0 ∧ ∀ v : V, 0 ≤ shapeValue F (B p.1) f p.2 v := by
  apply hK.eventually_forall_of_forall_eventually
  intro p h
  by_cases hx : f p.2 = 0
  · have hs := regular_shape_near he (ha p h) (hax p h) (hF p h) (hf p h)
      (hB p h) (hp p h) hx (hr p h hx)
    filter_upwards [(continuousAt_snd (p := ((0 : ℝ),p))).eventually hs] with q hq
    exact fun _ => hq
  have hd : ContinuousAt (fun q : ℝ × (ℝ × V) => f q.2.2 - q.1) (0,p) :=
    ((hf p h).continuousAt.comp (f := fun q : ℝ × (ℝ × V) => q.2.2)
      (x := ((0 : ℝ),p)) (by fun_prop)).sub continuousAt_fst
  filter_upwards [hd.eventually_ne (y := 0) (by simpa using hx)] with q hq
  exact fun e => (hq (sub_eq_zero.mpr e)).elim

variable {n k : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ V)

/-- Uniform sign of the actual chart flux for the superlevel domain. -/
theorem small_level_flux {K : Set (ℝ × V)} (hK : IsCompact K)
    (he : F = a * f) (ha : ∀ p ∈ K, DifferentiableAt ℝ a p.2)
    (hax : ∀ p ∈ K, 0 < a p.2) (hF : ∀ p ∈ K, ContDiffAt ℝ 1 F p.2)
    (hf : ∀ p ∈ K, ContDiffAt ℝ 2 f p.2)
    (hB : ∀ p ∈ K, ContDiffAt ℝ 3 (Function.uncurry B) p)
    (hp : ∀ p ∈ K, ∀ v : V, v ≠ 0 → 0 < ⟪hessian (B p.1) p.2 v,v⟫)
    (hr : ∀ p ∈ K, f p.2 = 0 → fderiv ℝ f p.2 ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 < t → ∀ p ∈ K, f p.2 = t →
      ∀ α : V → Form V (k+1), DifferentiableAt ℝ α p.2 →
        (∀ᶠ y in 𝓝 p.2, f y = t → (α y).curryLeft (levelNormal (B p.1) f y) = 0) →
        ∀ z : Fin n → V, (∀ i, fderiv ℝ f p.2 (z i) = 0) →
          0 ≤ (chartVolume b).curryLeft (levelNormal (B p.1) f p.2) z →
            chartFlux b F (B p.1) α p.2 z ≤ 0 := by
  filter_upwards [uniform_regular_shape hK he ha hax hF hf hB hp hr] with t ht
  intro hpos p h hx α hα hz z htz ho
  obtain ⟨hreg,hs⟩ := ht p h hx
  have h₀ : 0 < F p.2 := by rw [he,Pi.mul_apply,hx]; exact mul_pos (hax p h) hpos
  have hH : ContDiffAt ℝ 3 (B p.1) p.2 :=
    (hB p h).comp p.2 (f := fun x => (p.1,x)) (by fun_prop)
  have hH' := hH.of_le (m := 2) (by norm_num)
  have hh (v w : V) : metric F (B p.1) p.2 v w =
      (F p.2)⁻¹ * ⟪hessian (B p.1) p.2 v,w⟫ := by
    rw [← tensor_inner,tensor_hessian,_root_.smul_apply,real_inner_smul_left]
  apply chart_boundary b ((hf p h).of_le (by norm_num))
    ((hF p h).differentiableAt one_ne_zero) h₀ hH' _ hα
    (levelNormal_differentiable hH (hf p h) (hp p h)) (levelNormal_negative (hp p h) hreg).ne
    (fun _ => levelNormal_tangent hH' (hp p h) h₀.ne') _ _ htz ho
  · intro v hv
    rw [hh]
    exact mul_pos (inv_pos.mpr h₀) (hp p h v hv)
  · intro v _
    rw [hh]
    exact mul_nonneg (inv_pos.mpr h₀).le (hs v)
  · rwa [hx]

end

end Dar.Forms.Projective
