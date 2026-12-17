module

public import Dar.PowerGap

@[expose] public section

/-!
# Normalization on the range of a positive form

Use the square root of the first form as the map onto its range.
A linear section gives coordinates on that range even in the
singular case. The pullback of any other form annihilating the
initial kernel is independent of the section.
-/

open LinearMap
open scoped RealInnerProductSpace

namespace Dar.PowerGap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X Y : V →ₗ[ℝ] V}

noncomputable def root (hX : X.IsPositive) : V →ₗ[ℝ] V where
  toFun x := ∑ i, (Real.sqrt (eig hX i) * ⟪x,basis hX i⟫) • basis hX i
  map_add' x y := by simp only [inner_add_left,mul_add,add_smul,Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [real_inner_smul_left,RingHom.id_apply,Finset.smul_sum,smul_smul,mul_left_comm c]

private theorem root_component (hX : X.IsPositive) (x : V) (i : Fin (Module.finrank ℝ V)) :
    ⟪root hX x,basis hX i⟫ = Real.sqrt (eig hX i) * ⟪x,basis hX i⟫ := by
  change ⟪∑ j, (Real.sqrt (eig hX j) * ⟪x,basis hX j⟫) • basis hX j,basis hX i⟫ = _
  rw [sum_inner, Finset.sum_eq_single i]
  · rw [real_inner_smul_left]
    simp
  · intro j _ h
    rw [real_inner_smul_left,(basis hX).inner_eq_zero h,mul_zero]
  · simp

private theorem root_square (hX : X.IsPositive) (x : V) : ‖root hX x‖^2 = ⟪X x,x⟫ := by
  rw [← (basis hX).sum_sq_inner_left,← eval_id hX,eval]
  apply Finset.sum_congr rfl
  intro i _
  rw [root_component,mul_pow,Real.sq_sqrt (eig_nonneg hX i),mul_comm,id_eq]

/-- The Euclidean space on which the first form becomes the identity. -/
noncomputable abbrev Reduced (hX : X.IsPositive) := LinearMap.range (root hX)

noncomputable def project (hX : X.IsPositive) : V →ₗ[ℝ] Reduced hX :=
  (root hX).rangeRestrict

noncomputable def lift (hX : X.IsPositive) : Reduced hX →ₗ[ℝ] V :=
  ((root hX).rangeRestrict.exists_rightInverse_of_surjective (root hX).range_rangeRestrict).choose

@[simp] theorem project_lift (hX : X.IsPositive) (y : Reduced hX) :
    project hX (lift hX y) = y :=
  DFunLike.congr_fun ((root hX).rangeRestrict.exists_rightInverse_of_surjective
    (root hX).range_rangeRestrict).choose_spec y

theorem project_norm (hX : X.IsPositive) (x : V) : ‖project hX x‖^2 = ⟪X x,x⟫ :=
  root_square hX x

theorem descend (hX : X.IsPositive) (hY : Y.IsPositive)
    (hk : ∀ z, ⟪X z,z⟫ = 0 → ⟪Y z,z⟫ = 0) {x y : V}
    (he : project hX x = project hX y) :
    ⟪Y x,x⟫ = ⟪Y y,y⟫ := by
  have hx : ⟪X (x-y),x-y⟫ = 0 := by
    rw [← project_norm hX,map_sub,he,sub_self,norm_zero]
    norm_num
  have hy := hk (x-y) hx
  rw [← project_norm hY,map_sub,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero] at hy
  rw [← project_norm hY,← project_norm hY,hy]

/-- The quadratic form of the power of the second operator after
normalization by the first, pulled back to the original space. -/
noncomputable def relative (hX : X.IsPositive) (hY : Y.IsPositive) (p : ℝ) (x : V) :=
  power (hY.adjoint_conj (lift hX)) p (project hX x)

@[simp] theorem relative_lift (hX : X.IsPositive) (hY : Y.IsPositive)
    (p : ℝ) (y : Reduced hX) :
    relative hX hY p (lift hX y) = power (hY.adjoint_conj (lift hX)) p y := by
  rw [relative,project_lift]

theorem relative_kernel (hX : X.IsPositive) (hY : Y.IsPositive)
    (p : ℝ) {x : V} (hx : ⟪X x,x⟫ = 0) : relative hX hY p x = 0 := by
  rw [← project_norm hX,sq_eq_zero_iff,norm_eq_zero] at hx
  simp [relative,hx,power,eval]

end Dar.PowerGap
