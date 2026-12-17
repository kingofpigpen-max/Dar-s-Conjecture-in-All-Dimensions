module

public import Dar.GibbsMaps

@[expose] public section

/-!
# Gram metrics for a segment of the Gibbs homotopy

The identity term controls directions outside the range of the Hessian.
Factoring the target Gram metric before estimating the exterior norm
preserves the small factor contributed by the velocity of the segment.
-/

open Module LinearMap exteriorPower
open scoped RealInnerProductSpace

namespace Dar.Gibbs
open Competitor

noncomputable section

variable {n k : ℕ} {A R S : E n →L[ℝ] E n} {B D : E n →ₗ[ℝ] E n}
  {t L : ℝ}

def gram (B : E n →ₗ[ℝ] E n) (t : ℝ) : E n →L[ℝ] E n :=
  (1 + t⁻¹ • (adjoint B ∘ₗ B) : E n →ₗ[ℝ] E n).toContinuousLinearMap

theorem gram_pos (B : E n →ₗ[ℝ] E n) (ht : 0 < t) : (gram B t).IsPositive :=
  (ContinuousLinearMap.isPositive_toLinearMap_iff _).mp (isPositive_one.add
    ((isPositive_adjoint_comp_self B).smul_of_nonneg (inv_nonneg.mpr ht.le)))

theorem gram_inner (B : E n →ₗ[ℝ] E n) (t : ℝ) (x : E n) :
    ⟪gram B t x,x⟫ = ‖x‖^2 + t⁻¹ * ‖B x‖^2 := by
  change ⟪x + t⁻¹ • adjoint B (B x),x⟫ = _
  rw [inner_add_left,real_inner_smul_left,adjoint_inner_left,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]

theorem gram_inv (B : E n →ₗ[ℝ] E n) (ht : 0 < t) : (gram B t).IsInvertible := by
  have hinj : Function.Injective (gram B t).toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change gram B t x = 0 at hx
    have he := gram_inner B t x
    rw [hx,inner_zero_left] at he
    exact norm_eq_zero.mp (le_antisymm (le_of_sq_le_sq
      ((le_add_of_nonneg_right (show 0 ≤ t⁻¹ * ‖B x‖^2 by positivity)).trans_eq
        (he.symm.trans (by norm_num : (0:ℝ) = 0^2))) le_rfl) (norm_nonneg _))
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj)),rfl⟩

theorem gram_factor (hA : A.IsPositive) (hR : R.IsPositive) (t : ℝ) :
    LinearMap.det (gram (A.toLinearMap ∘ₗ (root R).toLinearMap) t).toLinearMap =
      factor A R t := by
  let G := A.toLinearMap ∘ₗ (root R).toLinearMap
  have he : G ∘ₗ adjoint G = A.toLinearMap ∘ₗ R.toLinearMap ∘ₗ A.toLinearMap := by
    unfold G
    rw [adjoint_comp,(root_pos hR).toLinearMap.isSymmetric.adjoint_eq,
      hA.toLinearMap.isSymmetric.adjoint_eq,LinearMap.comp_assoc,
      ← LinearMap.comp_assoc A.toLinearMap (root R).toLinearMap (root R).toLinearMap,
      show (root R).toLinearMap ∘ₗ (root R).toLinearMap = R.toLinearMap from
        congrArg ContinuousLinearMap.toLinearMap (root_sq hR)]
  exact (Wedge.cyclic_det (adjoint G) G t⁻¹).trans (by rw [he]; rfl)

theorem gram_det_mono (ht : 0 < t) (hL : 1 ≤ L)
    (hd : ∀ x, ‖B x‖^2 ≤ L * ‖D x‖^2) :
    LinearMap.det (gram B t).toLinearMap ≤
      L^n * LinearMap.det (gram D t).toLinearMap := by
  have hn : finrank ℝ (E n) = n := by simp [E]
  rw [← congrArg (fun j : ℕ => L^j) hn,← LinearMap.det_smul]
  apply Wedge.det_mono (gram_pos B ht).toLinearMap
    ((gram_pos D ht).toLinearMap.smul_of_nonneg (zero_le_one.trans hL))
  intro x
  change ⟪gram B t x,x⟫ ≤ ⟪L • gram D t x,x⟫
  rw [real_inner_smul_left,gram_inner,gram_inner,mul_add,mul_left_comm L t⁻¹]
  exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) hL)
    (mul_le_mul_of_nonneg_left (hd x) (inv_nonneg.mpr ht.le))

theorem root_bound (hS : S.IsPositive) (hl : ‖S‖ ≤ L) (x : E n) :
    ‖root S x‖^2 ≤ L * ‖x‖^2 := by
  rw [root_norm hS,sq,←mul_assoc]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((S.le_opNorm x).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))) (norm_nonneg _))

theorem gram_source (hA : A.IsPositive) (hS : S.IsPositive) (ht : 0 < t)
    (hL : 1 ≤ L) (hl : ‖S‖ ≤ L) :
    LinearMap.det (gram (A.toLinearMap ∘ₗ S.toLinearMap) t).toLinearMap ≤
      L^n * factor A S t := by
  have he (B : E n →ₗ[ℝ] E n) :
      LinearMap.det (gram B t).toLinearMap = LinearMap.det (gram (adjoint B) t).toLinearMap := by
    refine (Wedge.cyclic_det (adjoint B) B t⁻¹).trans ?_
    rw [gram]
    rw [adjoint_adjoint]
    rfl
  rw [← gram_factor hA hS,he (A.toLinearMap ∘ₗ S.toLinearMap),
    he (A.toLinearMap ∘ₗ (root S).toLinearMap)]
  apply gram_det_mono ht hL
  intro x
  rw [adjoint_comp,adjoint_comp,hA.toLinearMap.isSymmetric.adjoint_eq,
    hS.toLinearMap.isSymmetric.adjoint_eq,(root_pos hS).toLinearMap.isSymmetric.adjoint_eq]
  have h := root_bound hS hl (root S (A x))
  rw [← ContinuousLinearMap.comp_apply,root_sq hS] at h
  exact h

theorem gram_blade (ht : 0 < t) (hL : 0 ≤ L)
    (hd : ∀ x, ‖D x‖^2 ≤ L * (‖x‖^2 + t⁻¹ * ‖B x‖^2)) (k : ℕ) :
    ‖(exteriorPower.map k D).toContinuousLinearMap‖^2 ≤
      (1+L)^n * LinearMap.det (gram B t).toLinearMap := by
  have hn : finrank ℝ (E n) = n := by simp [E]
  have hw := Wedge.norm_sq_det D zero_lt_one k
  rw [one_pow,one_mul] at hw
  refine hw.trans ?_
  rw [← congrArg (fun j : ℕ => (1+L)^j) hn,← LinearMap.det_smul]
  apply Wedge.det_mono (gram_pos D zero_lt_one).toLinearMap
    ((gram_pos B ht).toLinearMap.smul_of_nonneg (by positivity))
  intro x
  change ⟪gram D 1 x,x⟫ ≤ ⟪(1+L) • gram B t x,x⟫
  rw [real_inner_smul_left,gram_inner,gram_inner,inv_one,one_mul,add_mul,one_mul]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) (hd x)

end

end Dar.Gibbs
