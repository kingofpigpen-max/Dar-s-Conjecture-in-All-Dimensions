module

public import Dar.Conjecture
public import Dar.SharpBoxes
public import Dar.SharpRatio

@[expose] public section

/-!
# Optimal constant for the weighted inequality

The midpoint of two unit-volume boxes with complementary blocks
already forces the factor `2 * Real.sqrt n` in every even dimension.
-/

open MeasureTheory Set
open scoped Pointwise symmDiff

namespace Dar

variable {n : ℕ}

/-- The least constant for convex bodies of equal volume and all weights in `(0,1/2]`. -/
theorem weighted_optimal (hn : 2 ≤ n) (he : Even n) :
    IsLeast {C : ℝ | ∀ (K L : Set (Space n)), IsCompact K → IsCompact L →
      Convex ℝ K → Convex ℝ L → (interior K).Nonempty → (interior L).Nonempty →
      ∀ {t ε : ℝ}, volume.real K = volume.real L → 0 < t → t ≤ 1/2 → 0 ≤ ε →
      volume.real ((1-t) • K + t • L) ≤ (1+ε) * volume.real K →
      ∃ z : Space n, volume.real (K ∆ shift z L) ≤ C * Real.sqrt (ε/t) * volume.real K}
      (2 * Real.sqrt n) := by
  refine ⟨weighted_for_sets hn, ?_⟩
  intro C hC
  simp only [Set.mem_ofPred_eq] at hC
  obtain ⟨j, hjn⟩ := he
  have hj : 0 < j := by omega
  have hC₀ : 0 ≤ C := by
    obtain ⟨P, hK, _⟩ := sharp_boxes hj hj hjn (le_refl (1:ℝ))
    obtain ⟨z, hz⟩ := hC P.K P.K P.compactK P.compactK P.convexK P.convexK P.intK P.intK
      (t:=1/2) (ε:=1/2) rfl (by norm_num) le_rfl (by norm_num) (by
        rw [← P.convexK.add_smul (by norm_num : (0:ℝ) ≤ 1-1/2) (by norm_num : (0:ℝ) ≤ 1/2),
          sub_add_cancel, one_smul, hK]
        norm_num)
    norm_num [hK] at hz
    exact measureReal_nonneg.trans hz
  suffices hr : 32 * (j:ℝ) * j ≤ 2 * C^2 * n by
    apply le_of_sq_le_sq _ hC₀
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ) by positivity)
    have hd : (n:ℝ) = (j:ℝ) + j := by exact_mod_cast hjn
    rw [hd] at hr ⊢
    linarith only [hr]
  apply sharp_volume_ratio hj hj hjn
  intro x hx
  obtain ⟨P, hK, hL, hM, hv, _⟩ := sharp_boxes hj hj hjn hx
  let ε := ((1+x^j)/2)^j * ((1+(x^j)⁻¹)/2)^j - 1
  have hε : 0 ≤ ε := by
    have hp : 0 < x^j := pow_pos (zero_lt_one.trans_le hx) _
    apply sub_nonneg.mpr
    rw [← mul_pow]
    apply one_le_pow₀
    field_simp
    nlinarith only [sq_nonneg (x^j - 1)]
  have hm : volume.real ((1-(1:ℝ)/2) • P.K + ((1:ℝ)/2) • P.L) ≤
      (1+ε) * volume.real P.K := by
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num, ← smul_add,
      volume_real_dilate _ (by norm_num : (0:ℝ) ≤ 1/2), hK, hv, hjn, pow_add]
    unfold ε
    rw [div_pow, div_pow, div_pow, one_pow]
    exact le_of_eq (by ring)
  obtain ⟨z, hz⟩ := hC P.K P.L P.compactK P.compactL P.convexK P.convexL P.intK P.intL
    (hK.trans hL.symm) (by norm_num) le_rfl hε hm
  rw [hK, mul_one] at hz
  have ha := least_asymmetry P.compactK.measurableSet P.compactL.measurableSet
    ((ENNReal.toReal_eq_one_iff _).mp hK) ((ENNReal.toReal_eq_one_iff _).mp hL) P.maximum
  rw [hM] at ha
  have hs : 0 ≤ 2 * (1 - (x^(j*j))⁻¹) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ hx)))
  have h := pow_le_pow_left₀ hs ((ha.2 (mem_range_self z)).trans hz) 2
  rw [mul_pow C, Real.sq_sqrt (by positivity)] at h
  exact h.trans_eq (by unfold ε; ring)

end Dar
