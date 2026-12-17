module

public import Dar.FormChartBoundary

@[expose] public section

/-!
# The normal of a level in the Hessian metric

For the superlevel set of `f` use the negative gradient of `f` in
the Hessian metric. Its direction is unchanged by the projective
rescaling, and it remains regular at level zero.
-/

open Module ContinuousLinearMap Filter
open scoped RealInnerProductSpace Topology

namespace Dar.Forms.Projective

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F H f a : V → ℝ} {x : V}

def levelNormal (H f : V → ℝ) (x : V) : V :=
  -(hessian H x).inverse ((InnerProductSpace.toDual ℝ V).symm (fderiv ℝ f x))

theorem hessian_inner (H : V → ℝ) (x v w : V) :
    ⟪hessian H x v,w⟫ = fderiv ℝ (fderiv ℝ H) x v w := by
  rw [hessian,tensor_inner,metric,div_one]

theorem hessian_symm (hH : ContDiffAt ℝ 2 H x) (v w : V) :
    ⟪hessian H x v,w⟫ = ⟪hessian H x w,v⟫ := by
  rw [hessian,tensor_inner,tensor_inner,symmetric hH]

theorem hessian_invertible (hp : ∀ v : V, v ≠ 0 → 0 < ⟪hessian H x v,v⟫) :
    (hessian H x).IsInvertible := by
  have hi : Function.Injective (hessian H x) := by
    intro v w he
    by_contra h
    have h' := hp (v-w) (sub_ne_zero.mpr h)
    rw [map_sub,he,sub_self,inner_zero_left] at h'
    exact (lt_irrefl _) h'
  exact ⟨(LinearEquiv.ofInjectiveEndo (hessian H x).toLinearMap hi).toContinuousLinearEquiv,rfl⟩

theorem hessian_differentiable (hH : ContDiffAt ℝ 3 H x) :
    DifferentiableAt ℝ (hessian H) x :=
  tensor_differentiable (differentiableAt_const (1 : ℝ)) one_ne_zero hH

theorem levelNormal_differentiable (hH : ContDiffAt ℝ 3 H x)
    (hf : ContDiffAt ℝ 2 f x) (hp : ∀ v : V, v ≠ 0 → 0 < ⟪hessian H x v,v⟫) :
    DifferentiableAt ℝ (levelNormal H f) x := by
  let D := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hu := (hessian_differentiable hH).clm_inverse_of_completeSpace (hessian_invertible hp)
  exact (hu.clm_apply (D.differentiableAt.comp x hd)).neg

theorem levelNormal_inner (hp : ∀ v : V, v ≠ 0 → 0 < ⟪hessian H x v,v⟫)
    (f : V → ℝ) (v : V) :
    ⟪hessian H x (levelNormal H f x),v⟫ = -fderiv ℝ f x v := by
  rw [levelNormal,map_neg,(hessian_invertible hp).self_apply_inverse,
    inner_neg_left,InnerProductSpace.toDual_symm_apply]

theorem levelNormal_negative (hp : ∀ v : V, v ≠ 0 → 0 < ⟪hessian H x v,v⟫)
    (hr : fderiv ℝ f x ≠ 0) : fderiv ℝ f x (levelNormal H f x) < 0 := by
  have hn : levelNormal H f x ≠ 0 := by
    intro h
    apply hr
    ext v
    have he := levelNormal_inner hp f v
    simpa [h] using he.symm
  have h := hp _ hn
  rw [levelNormal_inner hp] at h
  exact neg_pos.mp h

theorem levelNormal_tangent (hH : ContDiffAt ℝ 2 H x)
    (hp : ∀ v : V, v ≠ 0 → 0 < ⟪hessian H x v,v⟫) (hx : F x ≠ 0)
    {v : V} (hv : metric F H x v (levelNormal H f x) = 0) : fderiv ℝ f x v = 0 := by
  rw [← tensor_inner,tensor_hessian,_root_.smul_apply,real_inner_smul_left,
    hessian_symm hH,levelNormal_inner hp] at hv
  exact neg_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left (inv_ne_zero hx))

def shapeValue (F H f : V → ℝ) (x v : V) : ℝ :=
  ⟪hessian H x v,shape F (levelNormal H f) x 1 v⟫

theorem shapeValue_zero_level (he : F = a * f) (ha : DifferentiableAt ℝ a x)
    (hf : DifferentiableAt ℝ f x) (hax : 0 < a x) (hx : f x = 0)
    (hp : ∀ v : V, v ≠ 0 → 0 < ⟪hessian H x v,v⟫) (hr : fderiv ℝ f x ≠ 0)
    {v : V} (hv : v ≠ 0) : 0 < shapeValue F H f x v := by
  have hn := levelNormal_negative hp hr
  rw [shapeValue,shape,one_smul,he,Pi.mul_apply,hx,mul_zero,zero_smul,
    zero_sub,_root_.neg_apply,_root_.smul_apply,id_apply,inner_neg_right,
    real_inner_smul_right,fderiv_mul ha hf]
  simp only [_root_.add_apply,_root_.smul_apply,hx,smul_eq_mul,zero_mul,add_zero]
  exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hax hn) (hp _ hv))

end

end Dar.Forms.Projective
