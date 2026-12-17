module

public import Dar.PureCut

@[expose] public section

/-!
# Normalization after cutting

Translate the two bodies and their intersection by the same vector.
Then apply the homothety which gives the intersection unit volume.
The contact measures scale with degree n−1. In particular, their
pairings with correspondingly scaled bodies acquire the reciprocal
of the original intersection volume.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise

namespace Dar.Cut
open Competitor

variable {n : ℕ} {t p : ℝ} {X Y Z : ConvexBody (E n)}
  {μ ν : Measure (U n)}

private theorem scale_mixed (hn : 0 < n) (K L : ConvexBody (E n)) (ht : 0 < t) :
    mixedQuermassintegral 0 (t • K) L = t^(n-1) * mixedQuermassintegral 0 K L := by
  have he : mixedQuermassintegral 0 (t • K) (t • L) = t^n * mixedQuermassintegral 0 K L := by
    have h₁ (A B : ConvexBody (E n)) :
        mixedQuermassintegral 0 A B = mixedVolume (fun i : Fin n => if i.val + 1 < n then A else B) := by
      rw [mixedQuermassintegral_def]
      congr 1
      funext i
      by_cases hi : i.val + 1 < n
      · simp [hi]
      · simp [show i.val + 1 = n by omega]
    rw [h₁,h₁]
    simpa [smul_ite] using mixedVolume_smul
      (fun i : Fin n => if i.val + 1 < n then K else L) (c := fun _ => t) (fun _ => ht.le)
  rw [mixedQuermassintegral_smul_right hn ht.le] at he
  apply mul_left_cancel₀ ht.ne'
  rw [he, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]

/-- Homogeneity of the top area measure, with no assumption on the
position or the affine dimension of the body. -/
theorem areaMeasure_smul (hn : 0 < n) (K : ConvexBody (E n)) {t : ℝ} (ht : 0 < t) :
    areaMeasure (n-1) (t • K) = ENNReal.ofReal (t^(n-1)) • areaMeasure (n-1) K := by
  have : IsFiniteMeasure (ENNReal.ofReal (t^(n-1)) • areaMeasure (n-1) K) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  apply measure_eq_of_integral_innerSupportFun_eq
  intro L
  rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg ht.le _), smul_eq_mul]
  apply mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne') : (n : ℝ)⁻¹ ≠ 0)
  rw [mul_left_comm (n : ℝ)⁻¹ (t^(n-1)),
    ← mixedQuermassintegral_eq_inv_mul_integral_areaMeasure hn le_rfl,
    ← mixedQuermassintegral_eq_inv_mul_integral_areaMeasure hn le_rfl, Nat.sub_self]
  exact scale_mixed hn K L ht

/-- Normalization of a single mixed support pairing. -/
theorem scale_pair (hn : 0 < n) {t p : ℝ} (ht : 0 < t) (hp : t^n * p = 1)
    (μ : Measure (U n)) (H : ConvexBody (E n)) :
    Dual.pair (ENNReal.ofReal (t^(n-1)) • μ) (t • H) = Dual.pair μ H / p := by
  have he : h (t • H) = fun u => t * h H u := funext fun _ => innerSupportFun_smul ht.le _ _
  have hp' : p ≠ 0 := right_ne_zero_of_mul_eq_one hp
  unfold Dual.pair
  rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg ht.le _),
    smul_eq_mul, he, integral_const_mul, ← mul_assoc (t^(n-1)), ← pow_succ,
    Nat.sub_add_cancel hn, eq_div_iff hp']
  linear_combination ((n : ℝ)⁻¹ * ∫ v, h H v ∂μ) * hp

private theorem scale_support (a : E n) (ht : 0 < t)
    (hx : ∀ᵐ u ∂μ, h Z u = h X u) :
    ∀ᵐ u ∂ENNReal.ofReal (t^(n-1)) • μ,
      h (t • (a +ᵥ Z)) u = h (t • (a +ᵥ X)) u := by
  apply Measure.ae_smul_measure
  filter_upwards [hx] with u hu
  unfold h at hu ⊢
  rw [innerSupportFun_smul ht.le, innerSupportFun_smul ht.le,
    innerSupportFun_vadd, innerSupportFun_vadd, hu]

/-- Transfer the split and the two contact identities to the translated,
unit-volume position. The complementary balance follows from the split. -/
theorem scale_contacts (hn : 0 < n) {t p : ℝ} (ht : 0 < t) (hp : t^n * p = 1)
    (a : E n) (hi : 0 ∈ interior (↑(a +ᵥ Z) : Set (E n)))
    (hv : volume.real (Z : Set (E n)) = p) (hs : areaMeasure (n-1) Z = μ + ν)
    (hx : ∀ᵐ u ∂μ, h Z u = h X u) (hy : ∀ᵐ u ∂ν, h Z u = h Y u)
    (hν : (∫ u : U n, u.val ∂ν) = 0) :
    Contacts (t • (a +ᵥ X)) (t • (a +ᵥ Y)) (t • (a +ᵥ Z))
      (ENNReal.ofReal (t^(n-1)) • μ) (ENNReal.ofReal (t^(n-1)) • ν) := by
  have hi' : 0 ∈ interior (↑(t • (a +ᵥ Z)) : Set (E n)) := by
    rw [coe_smul, interior_smul₀ ht.ne']
    exact ⟨0,hi,smul_zero _⟩
  refine ⟨hi', ?_, ?_, scale_support a ht hx, scale_support a ht hy, ?_⟩
  · rw [coe_smul, coe_vadd, Measure.real, Measure.addHaar_smul_of_nonneg volume ht.le,
      measure_vadd, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg ht.le _), ← Measure.real, hv, hp]
  · rw [area, Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure hn _ hi',
      areaMeasure_smul hn _ ht, areaMeasure_vadd, hs, smul_add]
  · rw [integral_smul_measure, hν, smul_zero]

end Dar.Cut
