module

public import Dar.FormTransitionConnection

@[expose] public section

/-!
# Projective invariance of the flux and energy

The covariant derivative has no inhomogeneous term in overlapping
affine sections. The Jacobian of the coordinate change cancels the
factor in the projective density. Thus the flux transforms as an
ordinary differential form and the energy as a top density.
-/

open Module Filter ContinuousLinearMap
open scoped Topology RealInnerProductSpace

namespace Dar.Forms.Projective

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n k : ℕ} {F H G B r : V → ℝ}
  {α β : V → Form V (k+1)} {g : V → V} {x : V}

theorem Fractional.tensor_transform (h : Fractional r g x)
    (hG : G =ᶠ[𝓝 x] r • (F ∘ g)) (hH : ContDiffAt ℝ 2 H (g x))
    (hB : B =ᶠ[𝓝 x] r • (H ∘ g)) :
    tensor G B x = (adjoint (fderiv ℝ g x)).comp ((tensor F H (g x)).comp (fderiv ℝ g x)) := by
  ext v
  apply ext_inner_right ℝ
  intro w
  rw [comp_apply,adjoint_inner_left,comp_apply,tensor_inner,tensor_inner,metric,metric,
    hG.self_of_nhds,(hB.fderiv (𝕜 := ℝ)).fderiv_eq,h.hessian_transform hH]
  exact mul_div_mul_left _ _ h.positive.ne'

variable (b : OrthonormalBasis (Fin (n+1)) ℝ V)

theorem invertible_of_component_det {A : V →L[ℝ] V} (h : (components b A).det ≠ 0) :
    A.IsInvertible := by
  have he : components b A = LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix_apply,← Module.Basis.coord_apply,b.toBasis_coord_real]
    rfl
  rw [he,LinearMap.det_toMatrix] at h
  exact ⟨(LinearMap.equivOfDetNeZero A.toLinearMap h).toContinuousLinearEquiv,rfl⟩

omit [FiniteDimensional ℝ V] in
theorem density_transform (hG : G =ᶠ[𝓝 x] r • (F ∘ g))
    (hd : (components b (fderiv ℝ g x)).det = (r x ^ (n+2))⁻¹) :
    density (n+1) G x = (components b (fderiv ℝ g x)).det * density (n+1) F (g x) := by
  rw [density,density,hG.self_of_nhds,hd]
  change ((r x * F (g x)) ^ (n+2))⁻¹ = _
  rw [mul_pow,mul_inv]

theorem Fractional.flux_transform (h : Fractional r g x)
    (hd : (components b (fderiv ℝ g x)).det = (r x ^ (n+2))⁻¹)
    (hF : DifferentiableAt ℝ F (g x)) (hx : F (g x) ≠ 0) (hG : G =ᶠ[𝓝 x] r • (F ∘ g))
    (hH : ContDiffAt ℝ 2 H (g x)) (hB : B =ᶠ[𝓝 x] r • (H ∘ g))
    (hα : DifferentiableAt ℝ α (g x))
    (hβ : β =ᶠ[𝓝 x] fun y => (α (g y)).compContinuousLinearMap (fderiv ℝ g y)) :
    chartFlux b G B β x =
      (chartFlux b F H α (g x)).compContinuousLinearMap (fderiv ℝ g x) := by
  have hn : (components b (fderiv ℝ g x)).det ≠ 0 := by
    rw [hd]; exact inv_ne_zero (pow_ne_zero _ h.positive.ne')
  have hp := fluxForm_pull b (invertible_of_component_det b hn) (density (n+1) F (g x))
    (tensor F H (g x)) (α (g x)) (covariantLinear F α (g x)) (covariantLinear G β x)
    (h.covariant_transform hF hx hG hα hβ)
  rw [chartFlux,chartFlux,h.tensor_transform hG hH hB,hβ.self_of_nhds,
    density_transform b hG hd,← inv_smul_smul₀ hn
      ((fluxForm b _ _ _ _).compContinuousLinearMap _),← hp]
  rw [fluxForm,fluxForm,mul_inv,mul_smul]

theorem Fractional.energy_transform (h : Fractional r g x)
    (hd : (components b (fderiv ℝ g x)).det = (r x ^ (n+2))⁻¹)
    (hG : G =ᶠ[𝓝 x] r • (F ∘ g)) (hH : ContDiffAt ℝ 2 H (g x))
    (hB : B =ᶠ[𝓝 x] r • (H ∘ g)) (φ : Form V k) :
    chartEnergy b G B (φ.compContinuousLinearMap (fderiv ℝ g x)) x =
      (components b (fderiv ℝ g x)).det * chartEnergy b F H φ (g x) := by
  have hn : (components b (fderiv ℝ g x)).det ≠ 0 := by
    rw [hd]; exact inv_ne_zero (pow_ne_zero _ h.positive.ne')
  rw [chartEnergy,chartEnergy,h.tensor_transform hG hH hB,
    weightedPair_pullback b (invertible_of_component_det b hn),density_transform b hG hd,
    sq,mul_assoc,mul_div_mul_left _ _ hn,mul_div_assoc]

end

end Dar.Forms.Projective
