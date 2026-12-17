module

public import Dar.FormFittedChart
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables

@[expose] public section

/-!
# Change of variables in a straightened chart

The oriented pole Jacobian is positive. The change of coordinates
that straightens the level contributes an absolute determinant.
We record both the equality of integrals and the equivalence of
integrability, with no assumptions on the integrand.
-/

open Module Metric Filter TauCeti Set MeasureTheory Bundle
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  {F B : W → ℝ} {t : ℝ} (u : sphere (0 : W) 1) {e : Plane n}
  (hF : Defining F) (hB : Support B)

include hF hB in
theorem poleJacobian (x : Plane n) :
    riemannianJacobian (I := 𝓡 (n+1))
      (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis (ψ o u) x =
        (radius o u x ^ (n+2))⁻¹ := by
  let := o.sphereOrientation.fact_finrank_tangentSpace (ψ o u x)
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  have hv : parameterVolume b o.sphereOrientation (ψ o u) x =
      (radius o u x ^ (n+2))⁻¹ := (radial o u hF hB).jacobian x
  have he : |parameterVolume b o.sphereOrientation (ψ o u) x| =
      (radius o u x ^ (n+2))⁻¹ := by
    rw [hv,abs_of_pos (inv_pos.mpr (pow_pos (radius_pos o u x) _))]
  rw [parameterVolume,riemannianVolumeForm_apply,
    Orientation.abs_volumeForm_apply_eq_sqrt_det_gram] at he
  rw [riemannianJacobian_eq_sqrt_det_gram]
  exact he

variable [MeasurableSpace W] [BorelSpace W]

include hF hB in
theorem pole_change {s : Set (Plane n)} (hs : MeasurableSet s)
    (g : sphere (0 : W) 1 → ℝ) :
    ((∫ y in ψ o u '' s, g y ∂roundMeasure W n) =
      ∫ x in s, (radius o u x ^ (n+2))⁻¹ * g (ψ o u x)) ∧
    (IntegrableOn g (ψ o u '' s) (roundMeasure W n) ↔
      IntegrableOn (fun x => (radius o u x ^ (n+2))⁻¹ * g (ψ o u x)) s) := by
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  have hi : InjOn (ψ o u) s := (Function.LeftInverse.injective (σ_ψ o u)).injOn
  have hd : ∀ x ∈ s, MDifferentiableAt 𝓘(ℝ, Plane n) (𝓡 (n+1)) (ψ o u) x :=
    fun x _ => (smooth_ψ o u x).mdifferentiableAt (by simp)
  have h := b.toBasis.setIntegral_riemannianVolume_image_of_injOn rfl hs hi hd g
  have h' := b.toBasis.integrableOn_riemannianVolume_image_iff_of_injOn rfl hs hi hd g
  simpa only [b,OrthonormalBasis.addHaar_eq_volume,poleJacobian o u hF hB,smul_eq_mul]
    using And.intro h h'

namespace Fitted

variable {o u} (A : Fitted o u F B t e) {s : Set (Plane n)}

def jac (z : Plane n) : ℝ :=
  |(fderiv ℝ A.D.symm z).det| * (radius o u (A.D.symm z) ^ (n+2))⁻¹

include hF hB in
theorem param_change (hs : MeasurableSet s) (hd : s ⊆ A.D.target)
    (g : sphere (0 : W) 1 → ℝ) :
    ((∫ v in A.param '' s, g v ∂roundMeasure W n) =
      ∫ z in s, A.jac z * g (A.param z)) ∧
    (IntegrableOn g (A.param '' s) (roundMeasure W n) ↔
      IntegrableOn (fun z => A.jac z * g (A.param z)) s) := by
  have h : ∀ z ∈ s, HasFDerivWithinAt A.D.symm (fderiv ℝ A.D.symm z) s z :=
    fun z hz => ((A.D.inverse_smooth (hd hz)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hi : InjOn A.D.symm s := A.D.symm.injOn.mono hd
  have hm : MeasurableSet (A.D.symm '' s) :=
    (measurableEmbedding_of_fderivWithin hs h hi).measurableSet_range
      |>.congr (by ext; simp)
  obtain ⟨he,hg⟩ := pole_change o u hF hB hm g
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs h hi] at he
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs h hi] at hg
  simpa only [param,jac,show A.param = ψ o u ∘ A.D.symm from rfl,image_comp,
    Function.comp_apply,mul_assoc,smul_eq_mul] using And.intro he hg

end Fitted

end

end Dar.Forms.Projective.Pole
