module

public import Dar.PrekopaExterior

@[expose] public section

/-!
# Logarithmic curvature of a multiplicative map

Differentiating f((A+tD)A⁻¹(A+sE)) in both variables converts
the curvature of the representation to its first derivative on
the product DA⁻¹E. No formula for derivatives of minors is needed.
-/

open Set Filter Topology

namespace Dar.Prekopa

variable {R S : Type*} [NormedRing R] [NormedAlgebra ℝ R]
  [NormedRing S] [NormedAlgebra ℝ S] {f : R → S}

theorem line_deriv {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] (A D : U) (t : ℝ) :
    HasDerivAt (fun s : ℝ => A+s • D) D t := by
  simpa using ((hasDerivAt_id' t).smul_const D).const_add A

theorem deriv_line {U T : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {F : U → T} (hf : Differentiable ℝ F)
    (A D : U) : HasDerivAt (fun t : ℝ => F (A + t • D)) (fderiv ℝ F A D) 0 := by
  simpa only [zero_smul,add_zero,Function.comp_def] using
    ((hf _).hasFDerivAt.comp_hasDerivAt 0 (line_deriv A D 0))

theorem deriv2_line {U T : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup T] [NormedSpace ℝ T] {F : U → T} (hf : Differentiable ℝ (fderiv ℝ F))
    (A D E : U) :
    HasDerivAt (fun t : ℝ => fderiv ℝ F (A+t • D) E)
      (fderiv ℝ (fderiv ℝ F) A D E) 0 := by
  simpa using (deriv_line hf A D).clm_apply (hasDerivAt_const (0:ℝ) E)

private theorem derivative_product (hf : Differentiable ℝ f) (hm : ∀ x y, f (x*y) = f x * f y)
    {A : R} (ha : IsUnit A) (X E : R) :
    fderiv ℝ f X (X * Ring.inverse A * E) = (f X * f (Ring.inverse A)) * fderiv ℝ f A E := by
  have h := (deriv_line hf A E).const_mul (f X * f (Ring.inverse A))
  apply (deriv_line hf X _).unique
  apply h.congr_of_eventuallyEq
  filter_upwards with t
  rw [← hm,← hm,mul_add,mul_assoc X (Ring.inverse A) A,
    Ring.inverse_mul_cancel _ ha,mul_one,mul_smul_comm]

theorem curvature_product (hf : ContDiff ℝ 2 f) (hm : ∀ x y, f (x*y) = f x * f y)
    {A : R} (ha : IsUnit A) (D E : R) :
    fderiv ℝ (fderiv ℝ f) A D E + fderiv ℝ f A (D * Ring.inverse A * E) =
      fderiv ℝ f A D * f (Ring.inverse A) * fderiv ℝ f A E := by
  have hd := hf.differentiable (by norm_num)
  have hh : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h₀ := (deriv_line (hh.differentiable (by norm_num)) A D).clm_apply
    (line_deriv E (D * Ring.inverse A * E) 0)
  simp only [zero_smul,add_zero] at h₀
  have h₁ := ((deriv_line hd A D).mul_const (f (Ring.inverse A))).mul_const (fderiv ℝ f A E)
  refine h₀.unique (h₁.congr_of_eventuallyEq ?_)
  filter_upwards with t
  simp only [← derivative_product hd hm ha,add_mul,smul_mul_assoc,Ring.mul_inverse_cancel _ ha,one_mul]

theorem curvature_wedge {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (k : ℕ) {A : Operator V} (ha : IsUnit A) (D E : Operator V) :
    fderiv ℝ (fderiv ℝ (wedge k)) A D E + fderiv ℝ (wedge k) A (D * Ring.inverse A * E) =
      fderiv ℝ (wedge k) A D * wedge k (Ring.inverse A) * fderiv ℝ (wedge k) A E :=
  curvature_product (wedge_smooth k) (wedge_mul k) ha D E

end Dar.Prekopa
