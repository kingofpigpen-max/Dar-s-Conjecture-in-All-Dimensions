module

public import Dar.FormLocalSmooth
public import Dar.FormMirrorDifferential

@[expose] public section

/-!
# Orthogonality in the flattened chart

At the boundary the inverse chart carries the reflection axis
to the metric normal. Its differential sends the orthogonal
complement to the tangent space of the original level.
-/

open Module Metric Filter TauCeti Set MeasureTheory TopologicalSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

open Halfspace Vanishing

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] {o : Orientation ℝ W (Fin (n+1+1))}
  {u : sphere (0 : W) 1} {H Z F B : W → ℝ} {t p : ℝ} {e z : Plane n}

theorem regular_parameter (o : Orientation ℝ W (Fin (n+1+1)))
    (u : sphere (0 : W) 1) (hF : Defining F) (x : Plane n)
    (hr : mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere F) (ψ o u x) ≠ 0) :
    fderiv ℝ (onSphere F ∘ ψ o u) x ≠ 0 := by
  have hh := pole_positive o u x
  have he : (onSphere F ∘ ψ o u) ∘ σ o u =ᶠ[𝓝 (ψ o u x)] onSphere F := by
    have ho : IsOpen {v : sphere (0 : W) 1 | 0 < ⟪(u : W),(v : W)⟫} :=
      isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
    filter_upwards [ho.mem_nhds (x := ψ o u x) hh] with v hv
    simp only [Function.comp_apply,ψ_σ o u hv]
  have hψ := (ψ_smooth o u (σ o u (ψ o u x))).mdifferentiableAt (by norm_num)
  have hf := (hF.onSphere_smooth (n := n) (ψ o u (σ o u (ψ o u x)))).mdifferentiableAt
    (by norm_num)
  have hσ := (σ_smooth o u hh).mdifferentiableAt (by norm_num)
  intro hz
  apply hr
  ext v
  rw [he.symm.mfderiv_eq (I := 𝓡 (n+1)) (I' := 𝓘(ℝ, ℝ)),comp_apply,
    mfderiv_comp_apply (ψ o u x) (hf.comp _ hψ) hσ,mfderiv_eq_fderiv,σ_ψ,hz]
  simp only [comp_apply,_root_.zero_apply,map_zero]
  rfl

namespace Fitted

variable (A : Fitted o u F B t e) (hF : Defining F) (hB : Support B)

omit [FiniteDimensional ℝ W] in
include hF in
theorem tangent (hz : z ∈ A.D.target) (he : ⟪e,z⟫ = 0)
    (v : Plane n) (hv : ⟪e,v⟫ = 0) :
    fderiv ℝ (onSphere F ∘ ψ o u) (A.D.symm z) (fderiv ℝ A.D.symm z v) = 0 := by
  let c (r : ℝ) := z + r • v
  let g := onSphere F ∘ ψ o u
  have h₀ : c 0 = z := by simp [c]
  have hc : HasDerivAt c v 0 := by
    simpa [c] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  have hd : DifferentiableAt ℝ g (A.D.symm z) :=
    (contMDiffAt_iff_contDiffAt.mp ((hF.onSphere_smooth (n := n) _).comp _
      ((smooth_ψ o u _).of_le (by norm_num)))).differentiableAt (by norm_num)
  have hi := (A.D.inverse_smooth hz).differentiableAt (by simp)
  have hp : g ∘ A.D.symm ∘ c =ᶠ[𝓝 0] fun _ => t := by
    have hn := hc.continuousAt.preimage_mem_nhds (A.D.open_target.mem_nhds (h₀.symm ▸ hz))
    filter_upwards [hn] with r hr
    apply (A.boundary _ (A.D.map_target hr)).mp
    rw [A.D.inverse_height hr]
    simp [c,inner_add_right,real_inner_smul_right,he,hv]
  have hi' : HasDerivAt (A.D.symm ∘ c) (fderiv ℝ A.D.symm z v) 0 := by
    have h : HasFDerivAt A.D.symm (fderiv ℝ A.D.symm z) (c 0) := by
      rw [h₀]; exact hi.hasFDerivAt
    exact h.comp_hasDerivAt _ hc
  have hg : HasFDerivAt g (fderiv ℝ g (A.D.symm z)) ((A.D.symm ∘ c) 0) := by
    rw [Function.comp_apply,h₀]; exact hd.hasFDerivAt
  exact (hg.comp_hasDerivAt _ hi').unique ((hasDerivAt_const _ _).congr_of_eventuallyEq hp)

include hF hB in
theorem normal_orthogonal (hz : z ∈ A.D.target) (he : ⟪e,z⟫ = 0)
    (hreg : ∀ w, onSphere F w = t → mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere F) w ≠ 0)
    (v : Plane n) (hv : ⟪e,v⟫ = 0) :
    ⟪hessian (B ∘ lift o u) (A.D.symm z) (fderiv ℝ A.D.symm z e),
      fderiv ℝ A.D.symm z v⟫ = 0 := by
  have hx := (A.boundary _ (A.D.map_target hz)).mp ((A.D.inverse_height hz).trans he)
  have hr := regular_parameter o u hF _ (hreg _ hx)
  let N := levelNormal (B ∘ lift o u) (onSphere F ∘ ψ o u) (A.D.symm z)
  let d := fderiv ℝ A.f (A.D.symm z) N
  have hm : d • fderiv ℝ A.D.symm z e = N := A.D.inverse_normal hz he
  have hp := lift_pos o u hB (A.D.symm z)
  have hn : d ≠ 0 := by
    intro h
    rw [h,zero_smul] at hm
    have h' : fderiv ℝ (onSphere F ∘ ψ o u) (A.D.symm z) N < 0 := levelNormal_negative hp hr
    rw [← hm,map_zero] at h'
    exact lt_irrefl _ h'
  apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hn
  rw [← real_inner_smul_left,← map_smul,hm]
  exact (levelNormal_inner hp _ _).trans ((congrArg Neg.neg (A.tangent hF hz he v hv)).trans neg_zero)

end Fitted

end

end Dar.Forms.Projective.Pole
