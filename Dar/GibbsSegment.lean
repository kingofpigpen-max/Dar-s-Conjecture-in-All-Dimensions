module

public import Dar.GibbsImage

@[expose] public section

/-!
# Lower Jacobian bound on the first half of a segment

The derivative of a monotone map need not be symmetric. Move the
square root of the Hessian across the determinant and estimate the
Gram operator of the resulting map.
-/

open Module Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace ENNReal

namespace Dar.Gibbs
open Competitor

variable {n : ℕ} {F : E n → ℝ} {A : E n →L[ℝ] E n} {h C : ℝ} {S : Set (E n)}

open LinearMap

private theorem expansive {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V} (hA : ∀ x, 0 ≤ ⟪A x,x⟫) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ |LinearMap.det (1+t • A)| := by
  let M := 1+t • A
  have hm (x : V) : ⟪LinearMap.id (R:=ℝ) x,x⟫ ≤ ⟪(adjoint M ∘ₗ M) x,x⟫ := by
    rw [LinearMap.comp_apply,adjoint_inner_left,id_apply,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    change ‖x‖^2 ≤ ‖x+t • A x‖^2
    rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm (A x) x]
    linarith [mul_nonneg ht (hA x),sq_nonneg ‖t • A x‖]
  have hd := Wedge.det_mono isPositive_id (isPositive_adjoint_comp_self M) hm
  rw [det_comp,det_adjoint,star_trivial,det_id] at hd
  change 1 ≤ |LinearMap.det M|
  nlinarith [sq_abs (LinearMap.det M),abs_nonneg (LinearMap.det M)]

theorem product_det {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {A B : V →ₗ[ℝ] V} (hA : ∀ x, 0 ≤ ⟪A x,x⟫)
    (hB : B.IsPositive) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ |LinearMap.det (1+t • (A ∘ₗ B))| := by
  let R := PowerGap.root hB
  have hr : R ∘ₗ R = B := Wedge.root_comp hB
  have hs : R.IsSymmetric := Wedge.root_symm hB
  rw [← hr,← LinearMap.comp_assoc,Wedge.cyclic_det]
  apply expansive _ ht
  intro x
  rw [LinearMap.comp_apply,hs]
  exact hA (R x)

theorem segment_det {A B : E n →L[ℝ] E n} (hA : ∀ x, 0 ≤ ⟪A x,x⟫)
    (hB : B.IsPositive) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1/2)) :
    1 ≤ (2:ℝ)^n * |((1-s) • ContinuousLinearMap.id ℝ (E n) + s • A.comp B).det| := by
  have ht : 0 < 1-s := by linarith [hs.2]
  let D := A.toLinearMap ∘ₗ B.toLinearMap
  have hm : (1-s) • (1 + (s/(1-s)) • D) = (1-s) • (1 : E n →ₗ[ℝ] E n) + s • D := by
    rw [smul_add,smul_smul,mul_div_cancel₀ _ ht.ne']
  have he := product_det (A:=A.toLinearMap) hA hB.toLinearMap (div_nonneg hs.1 ht.le)
  change 1 ≤ (2:ℝ)^n * |LinearMap.det ((1-s) • (1 : E n →ₗ[ℝ] E n) + s • D)|
  rw [← hm,det_smul,finrank_euclideanSpace,Fintype.card_fin,abs_mul,
    abs_of_nonneg (pow_nonneg ht.le _),← mul_assoc,← mul_pow]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [hs.2])) he

noncomputable def interpolate (F : E n → ℝ) (G : E n → E n) (s : ℝ) (x : E n) :=
  (1-s) • x + s • G (gradient F x)

theorem interpolate_injective {G : E n → E n} (hc : ConvexOn ℝ univ F)
    (hd : Differentiable ℝ F) (hg : ∀ x y, x ≠ y → 0 < ⟪G x-G y,x-y⟫)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) (1/2)) : Function.Injective (interpolate F G s) := by
  intro x y he
  have ha : 0 < 1-s := by linarith [hs.2]
  unfold interpolate at he
  rcases hs.1.eq_or_lt with h|h
  · simpa [←h] using he
  by_cases heq : gradient F x = gradient F y
  · rw [heq] at he
    exact (smul_right_injective _ ha.ne') (add_right_cancel he)
  have hz : (1-s) • (x-y) + s • (G (gradient F x)-G (gradient F y)) = 0 := by
    rwa [smul_sub,smul_sub,sub_add_sub_comm,sub_eq_zero]
  have hh := congrArg (fun z => ⟪z,gradient F x-gradient F y⟫) hz
  simp only [inner_add_left,real_inner_smul_left,inner_zero_left] at hh
  rw [real_inner_comm (gradient F x-gradient F y) (x-y)] at hh
  exact False.elim ((add_pos_of_nonneg_of_pos
    (mul_nonneg ha.le (monotone_gradient hc hd y x)) (mul_pos h (hg _ _ heq))).ne' hh)

end Dar.Gibbs
