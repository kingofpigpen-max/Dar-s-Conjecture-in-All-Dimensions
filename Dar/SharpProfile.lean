module

public import Dar.SharpBoxes

@[expose] public section

/-!
# Sharp deficit at prescribed asymmetry

In dimension `n = 2j`, two complementary blocks of `j` coordinates
are dilated by reciprocal factors. Their product fixes the volume,
and their common dimension gives equality in Dar's inequality.
-/

open Set MeasureTheory
open scoped Pointwise symmDiff

namespace Dar

variable {n : ℕ}

/-- Parametrization by the nth root of the maximum overlap. -/
theorem sharp_profile_param (hn : 2 ≤ n) (he : Even n) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    ∃ P : Bodies n, volume.real P.K = 1 ∧ volume.real P.L = 1 ∧
      IsLeast (range fun z => volume.real (P.K ∆ shift z P.L)) (2 * (1 - s^n)) ∧
      radius volume n (P.K + P.L) / 2 - 1 = (1-s)^2 / (2*s) := by
  obtain ⟨j, hj⟩ := he
  have hj' : 0 < j := by omega
  let x := (s⁻¹ ^ 2) ^ (j : ℝ)⁻¹
  have hx : 1 ≤ x := Real.one_le_rpow (one_le_pow₀ ((one_le_inv₀ hs).mpr hs')) (by positivity)
  have hjx : x ^ j = s⁻¹ ^ 2 := Real.rpow_inv_natCast_pow (by positivity) hj'.ne'
  obtain ⟨P, hK, hL, hM, hv, _⟩ := sharp_boxes hj' hj' hj hx
  refine ⟨P, hK, hL, ?_, ?_⟩
  · have hm : P.M = s ^ n := by
      rw [hM, pow_mul, hjx, ← inv_pow, ← inv_pow, inv_inv, ← pow_mul, two_mul, ← hj]
    rw [← hm]
    exact least_asymmetry P.compactK.measurableSet P.compactL.measurableSet
      ((ENNReal.toReal_eq_one_iff _).mp hK) ((ENNReal.toReal_eq_one_iff _).mp hL) P.maximum
  · have hv' : volume.real (P.K + P.L) = (s + s⁻¹)^n := by
      rw [hv, hjx, ← mul_pow, hj, ← two_mul, pow_mul]
      congr 1
      rw [← inv_pow, inv_inv]
      field_simp
      ring
    rw [radius, hv', Real.pow_rpow_inv_natCast (by positivity) (by omega)]
    field_simp
    ring

/-- The exact minimum Brunn–Minkowski deficit for unit volumes is
attained at every prescribed relative asymmetry in even dimension. -/
theorem sharp_profile (hn : 2 ≤ n) (he : Even n) {A : ℝ} (ha : 0 ≤ A) (ha' : A < 2) :
    ∃ P : Bodies n, volume.real P.K = 1 ∧ volume.real P.L = 1 ∧
      IsLeast (range fun z => volume.real (P.K ∆ shift z P.L)) A ∧
      let s := (1 - A/2) ^ (n : ℝ)⁻¹
      radius volume n (P.K + P.L) / 2 - 1 = (1-s)^2 / (2*s) := by
  let s := (1 - A/2) ^ (n : ℝ)⁻¹
  have ht : 0 < 1 - A/2 := by linarith
  have hs : 0 < s := Real.rpow_pos_of_pos ht _
  have hs' : s ≤ 1 := Real.rpow_le_one ht.le (by linarith) (by positivity)
  obtain ⟨P, hK, hL, hA, hβ⟩ := sharp_profile_param hn he hs hs'
  have hp : s ^ n = 1 - A/2 := Real.rpow_inv_natCast_pow ht.le (by omega)
  rw [hp, show 2 * (1 - (1 - A/2)) = A by ring] at hA
  exact ⟨P, hK, hL, hA, hβ⟩

end Dar
