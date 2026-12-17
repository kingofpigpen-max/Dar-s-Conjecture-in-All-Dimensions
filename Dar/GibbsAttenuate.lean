module

public import Dar.GibbsGram

@[expose] public section

/-!
# Attenuation in the target Gram metric

The inverse Gram square root controls the velocity and the identity
part of the differential simultaneously. The remaining part is then
estimated in the source metric.
-/

open Module LinearMap exteriorPower
open scoped RealInnerProductSpace

namespace Dar.Gibbs
open Competitor

noncomputable section

variable {n k : ℕ} {A R S M D : E n →L[ℝ] E n} {B : E n →ₗ[ℝ] E n}
  {t L h s : ℝ}

def attenuate (B : E n →ₗ[ℝ] E n) (t : ℝ) := (root (gram B t)).inverse

theorem root_attenuate (B : E n →ₗ[ℝ] E n) (ht : 0 < t) (x : E n) :
    root (gram B t) (attenuate B t x) = x :=
  ((root_invertible (gram_pos B ht) (gram_inv B ht)).inverse_apply_eq.mp rfl).symm

theorem attenuate_identity (B : E n →ₗ[ℝ] E n) (ht : 0 < t) (x : E n) :
    ‖attenuate B t x‖^2 + t⁻¹ * ‖B (attenuate B t x)‖^2 = ‖x‖^2 := by
  rw [← gram_inner,← root_norm (gram_pos B ht),root_attenuate B ht]

theorem attenuate_contracts (B : E n →ₗ[ℝ] E n) (ht : 0 < t) (x : E n) :
    ‖attenuate B t x‖^2 ≤ ‖x‖^2 :=
  (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr ht.le) (sq_nonneg _))).trans_eq
    (attenuate_identity B ht x)

theorem attenuate_dual (B : E n →ₗ[ℝ] E n) (ht : 0 < t) (x : E n) :
    ‖attenuate B t (adjoint B x)‖^2 ≤ t * ‖x‖^2 := by
  let y := attenuate B t (adjoint B x)
  have he : ⟪y,y⟫ = ⟪x,B (attenuate B t y)⟫ := by
    have hs := (root_pos (gram_pos B ht)).toLinearMap.isSymmetric y (attenuate B t y)
    change ⟪root (gram B t) (attenuate B t (adjoint B x)),attenuate B t y⟫ =
      ⟪y,root (gram B t) (attenuate B t y)⟫ at hs
    rw [root_attenuate B ht,root_attenuate B ht,adjoint_inner_left] at hs
    exact hs.symm
  have hf : ‖B (attenuate B t y)‖^2 ≤ t * ‖y‖^2 := by
    apply (inv_mul_le_iff₀ ht).mp
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq (attenuate_identity B ht y)
  rw [real_inner_self_eq_norm_sq] at he
  have hb := pow_le_pow_left₀ (sq_nonneg _) (he.trans_le (real_inner_le_norm _ _)) 2
  rw [mul_pow] at hb
  by_cases hy : y = 0
  · change ‖y‖^2 ≤ _
    rw [hy,norm_zero]
    simpa using (mul_nonneg ht.le (sq_nonneg ‖x‖))
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hy))
  rw [← sq]
  exact (hb.trans (mul_le_mul_of_nonneg_left hf (sq_nonneg _))).trans_eq (by ring)

theorem attenuate_axis (hA : A.IsPositive) (hR : R.IsPositive) (ht : 0 < t)
    (x : E n) : ‖attenuate (A.toLinearMap ∘ₗ (root R).toLinearMap) t
      (root R (A x))‖^2 ≤ t * ‖x‖^2 := by
  have he := attenuate_dual (A.toLinearMap ∘ₗ (root R).toLinearMap) ht x
  rw [adjoint_comp,hA.toLinearMap.isSymmetric.adjoint_eq,
    (root_pos hR).toLinearMap.isSymmetric.adjoint_eq] at he
  exact he

theorem attenuate_deriv (hA : A.IsPositive) (hR : R.IsPositive) (hL : 1 ≤ L)
    (hl : ‖R‖ ≤ L) (hh : 0 < h) (ht : h ≤ t) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hm : ‖M‖ ≤ 2)
    (hd : ∀ x, D x = (1-s) • x + t⁻¹ • A (M (A (S x)))) (x : E n) :
    ‖attenuate (A.toLinearMap ∘ₗ (root R).toLinearMap) t (root R (D x))‖^2 ≤
      (2*L+8) * (‖x‖^2 + h⁻¹ * ‖A (S x)‖^2) := by
  let B := A.toLinearMap ∘ₗ (root R).toLinearMap
  let J := attenuate B t
  have hp := hh.trans_le ht
  have he : ‖(1-s) • J (root R x)‖^2 ≤ L * ‖x‖^2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs')]
    have hj := (attenuate_contracts B hp (root R x)).trans (root_bound hR hl x)
    exact (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hs') (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hs)) 2).trans hj
  have hf : ‖t⁻¹ • J (root R (A (M (A (S x)))))‖^2 ≤ 4 * (h⁻¹ * ‖A (S x)‖^2) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),mul_pow]
    have hb := attenuate_axis hA hR hp (M (A (S x)))
    have hu := pow_le_pow_left₀ (norm_nonneg _) ((M.le_opNorm (A (S x))).trans
      (mul_le_mul_of_nonneg_right hm (norm_nonneg _))) 2
    refine (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hu hp.le))
      (sq_nonneg _)).trans ?_
    rw [show t⁻¹^2 * (t * (2 * ‖A (S x)‖)^2) = 4 * (t⁻¹ * ‖A (S x)‖^2) by
      field_simp; ring]
    gcongr
  rw [hd,map_add,map_smul,map_smul,map_add,map_smul,map_smul]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  have h₁ : 0 ≤ L * (h⁻¹ * ‖A (S x)‖^2) := by positivity
  nlinarith only [he,hf,h₁,sq_nonneg ‖x‖,
    sq_nonneg (‖(1-s) • J (root R x)‖ - ‖t⁻¹ • J (root R (A (M (A (S x)))))‖)]

end

end Dar.Gibbs
