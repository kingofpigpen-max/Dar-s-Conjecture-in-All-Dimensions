module

public import Dar.FormParallel
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-!
# The metric in the moving frame

The ambient inner product is fixed. Pull back the normalized Hessian
by the first-order parallel frame. The derivative at zero represents
the covariant derivative of the metric.
-/

open Module
open scoped RealInnerProductSpace

namespace Dar.Forms.Projective

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {x : V} {F H : V → ℝ}

def tensor (F H : V → ℝ) (x : V) : V →L[ℝ] V :=
  (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((F x)⁻¹ • fderiv ℝ (fderiv ℝ H) x)

theorem tensor_inner (F H : V → ℝ) (x v w : V) :
    ⟪tensor F H x v,w⟫ = metric F H x v w :=
  dualHessian_inner F H x v w

theorem tensor_differentiable (hF : DifferentiableAt ℝ F x) (hx : F x ≠ 0)
    (hH : ContDiffAt ℝ 3 H x) : DifferentiableAt ℝ (tensor F H) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ H)) x :=
    ((hH.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let T : (V →L[ℝ] ℝ) →L[ℝ] V :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact (differentiableAt_const T).clm_comp ((hF.inv hx).smul hd)

theorem tensor_derivative_inner (hF : DifferentiableAt ℝ F x) (hx : F x ≠ 0)
    (hH : ContDiffAt ℝ 3 H x) (v w z : V) :
    ⟪fderiv ℝ (tensor F H) x v w,z⟫ =
      deriv (fun t : ℝ => metric F H (x + t • v) w z) 0 := by
  have hw := (along (tensor_differentiable hF hx hH) v).clm_apply (hasDerivAt_const 0 w)
  have he := (HasDerivAt.inner ℝ hw (hasDerivAt_const 0 z)).deriv
  simpa only [map_zero,add_zero,inner_zero_right,zero_add,tensor_inner] using he.symm

def metricCurve (F H : V → ℝ) (x v : V) (t : ℝ) : V →L[ℝ] V :=
  (ContinuousLinearMap.id ℝ V - t • ContinuousLinearMap.adjoint (gamma F x v)).comp
    ((tensor F H (x+t • v)).comp (transport F x v t))

theorem metricCurve_inner (F H : V → ℝ) (x v w z : V) (t : ℝ) :
    ⟪metricCurve F H x v t w,z⟫ =
      metric F H (x + t • v) (transport F x v t w) (transport F x v t z) := by
  have he : ContinuousLinearMap.adjoint (transport F x v t) =
      ContinuousLinearMap.id ℝ V - t • ContinuousLinearMap.adjoint (gamma F x v) := by
    simp [transport]
    ext a
    exact ext_inner_right ℝ fun b => ContinuousLinearMap.adjoint_inner_left _ _ _
  rw [metricCurve,← he,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.comp_apply,tensor_inner]

def metricRate (F H : V → ℝ) (x v : V) : V →L[ℝ] V :=
  (-(ContinuousLinearMap.adjoint (gamma F x v))).comp (tensor F H x) +
    (fderiv ℝ (tensor F H) x v + (tensor F H x).comp (-gamma F x v))

theorem metricCurve_derivative (hF : DifferentiableAt ℝ F x) (hx : F x ≠ 0)
    (hH : ContDiffAt ℝ 3 H x) (v : V) :
    HasDerivAt (metricCurve F H x v) (metricRate F H x v) 0 := by
  have hleft : HasDerivAt (fun t : ℝ => ContinuousLinearMap.id ℝ V -
      t • ContinuousLinearMap.adjoint (gamma F x v)) (-(ContinuousLinearMap.adjoint
        (gamma F x v))) 0 := by
    simpa only [zero_sub,one_smul] using!
      (hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.id ℝ V)).sub
        ((hasDerivAt_id' (0 : ℝ)).smul_const (ContinuousLinearMap.adjoint (gamma F x v)))
  have hright := (along (tensor_differentiable hF hx hH) v).clm_comp
    (transport_derivative F x v)
  simpa only [transport_zero,zero_smul,zero_add,add_zero,sub_zero,
    ContinuousLinearMap.comp_id,ContinuousLinearMap.id_comp] using! hleft.clm_comp hright

theorem metricRate_inner (hF : DifferentiableAt ℝ F x) (hx : F x ≠ 0)
    (hH : ContDiffAt ℝ 3 H x) (v w z : V) :
    ⟪metricRate F H x v w,z⟫ = metricCovariant F H x v w z := by
  simp only [metricRate,metricCovariant,_root_.add_apply,_root_.neg_apply,
    ContinuousLinearMap.comp_apply,map_neg,inner_neg_left,inner_add_left,
    ContinuousLinearMap.adjoint_inner_left,tensor_inner,tensor_derivative_inner hF hx hH,
    gamma_apply]
  ring

theorem metricRate_codazzi (hF : DifferentiableAt ℝ F x) (hx : F x ≠ 0)
    (hH : ContDiffAt ℝ 3 H x) (v w : V) : metricRate F H x v w = metricRate F H x w v := by
  apply ext_inner_right ℝ
  intro z
  rw [metricRate_inner hF hx hH,metricRate_inner hF hx hH,codazzi hF hx hH]

theorem metricCurve_zero (h : ∀ v w, metric F H x v w = ⟪v,w⟫) (v : V) :
    metricCurve F H x v 0 = .id ℝ V := by
  ext w
  apply ext_inner_right ℝ
  intro z
  rw [metricCurve_inner,transport_zero,zero_smul,add_zero,h]
  rfl

end

end Dar.Forms.Projective
