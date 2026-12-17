module

public import Dar.EllipsoidPoint
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# The radius operator of an ellipsoid

The differential of the support point is the pullback of the
differential of normalization. Its image is perpendicular to the
supporting direction.
-/

open MeasureTheory Metric Set ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace Dar.Boundary.Ellipsoid
open Competitor ContinuousLinearMap

variable {n : ℕ} {T : E n →L[ℝ] E n} {u : U n} {x y : E n}


private theorem hasDeriv_norm (hx : x ≠ 0) :
    HasFDerivAt (fun z => ‖z‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hd := (Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  simp only [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] at hd
  convert hd using 1
  ext v
  simp only [smul_apply,two_smul,add_apply,smul_eq_mul]
  field_simp
  ring

noncomputable def unitDeriv (x : E n) : E n →L[ℝ] E n :=
  ‖x‖⁻¹ • ContinuousLinearMap.id ℝ (E n) +
    ((-(‖x‖^2)⁻¹) • (‖x‖⁻¹ • innerSL ℝ x)).smulRight x

theorem unitDeriv_spec (hx : x ≠ 0) :
    HasFDerivAt NormedSpace.normalize (unitDeriv x) x := by
  have h := (hasDerivAt_inv (norm_ne_zero_iff.mpr hx)).comp_hasFDerivAt x (hasDeriv_norm hx)
  exact h.smul (hasFDerivAt_id (𝕜 := ℝ) x)

theorem unitDeriv_apply (x v : E n) :
    unitDeriv x v = ‖x‖⁻¹ • v - (⟪x,v⟫ / ‖x‖^3) • x := by
  simp only [unitDeriv,add_apply,smul_apply,id_apply,smulRight_apply,innerSL_apply_apply,
    smul_eq_mul,sub_eq_add_neg,← neg_smul]
  congr 2
  ring

theorem unitDeriv_inner (hx : x ≠ 0) (v : E n) : ⟪x,unitDeriv x v⟫ = 0 := by
  rw [unitDeriv_apply,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  have hp := norm_ne_zero_iff.mpr hx
  field_simp
  ring

noncomputable def radius (T : E n →L[ℝ] E n) (x : E n) : E n →L[ℝ] E n :=
  (adjoint T).comp ((unitDeriv (T x)).comp T)

theorem point_deriv (h : T x ≠ 0) : HasFDerivAt (point T) (radius T x) x :=
  (adjoint T).hasFDerivAt.comp x ((unitDeriv_spec h).comp x T.hasFDerivAt)

theorem radius_tangent (h : T x ≠ 0) (v : E n) : ⟪x,radius T x v⟫ = 0 := by
  rw [radius,comp_apply,comp_apply,adjoint_inner_right,unitDeriv_inner h]

theorem radius_continuousAt (h : T x ≠ 0) : ContinuousAt (radius T) x := by
  have hn : ‖T x‖ ≠ 0 := norm_ne_zero_iff.mpr h
  unfold radius unitDeriv
  change ContinuousAt (fun y => (adjoint T).comp
    ((‖T y‖⁻¹ • ContinuousLinearMap.id ℝ (E n) +
      smulRightL ℝ (E n) (E n) ((-(‖T y‖^2)⁻¹) • (‖T y‖⁻¹ • innerSL ℝ (T y))) (T y)).comp T)) x
  fun_prop (disch := first | assumption | positivity)

end Dar.Boundary.Ellipsoid
