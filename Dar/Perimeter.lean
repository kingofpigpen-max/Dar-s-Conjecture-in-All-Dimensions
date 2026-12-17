module

public import Dar.Bodies

@[expose] public section

/-!
# Anisotropic perimeter for two bodies of unit volume

Here `q` is the anisotropic perimeter divided by `n`. The upper bound for
the sum volume is the input from mixed volumes. Dar's inequality and
the tangent estimate in `Dar.Stability` then give both inequalities of
Corollary 1.6 with the minimizing translated symmetric difference.
-/

open MeasureTheory Set
open scoped Pointwise symmDiff

namespace Dar.Bodies

variable {n : ℕ} (P : Bodies n)

private theorem perimeter_coefficient (hn : 2 ≤ n) :
    1 - 2 / (2 : ℝ) ^ n = 1 - 1 / (2 : ℝ) ^ (n - 1) ∧
      0 < 1 - 1 / (2 : ℝ) ^ (n - 1) := by
  constructor
  · have h : (2 : ℝ) ^ n = 2 ^ (n - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [h]
    field_simp
  · exact sub_pos.mpr ((div_lt_one (by positivity)).mpr
      (one_lt_pow₀ (by norm_num) (by omega)))

/-- Corollary 1.6 at unit volume, retaining the actual minimum over
translations and the intermediate overlap deficit. -/
theorem perimeter (hn : 2 ≤ n) (hd : P.Bound)
    (hK : volume.real P.K = 1) (hL : volume.real P.L = 1)
    {q : ℝ} (hq : 1 ≤ q) (hm : volume.real (P.K + P.L) ≤ (1 + q) ^ n - q ^ n + 1) :
    let s := P.M ^ (n : ℝ)⁻¹
    let c := 1 - 1 / (2 : ℝ) ^ (n - 1)
    IsLeast (range fun z => volume.real (P.K ∆ shift z P.L)) (2 * (1 - P.M)) ∧
      (1 - s) ^ 2 / (s * c) ≤ q - 1 ∧
      (2 * (1 - P.M)) ^ 2 / (4 * (n : ℝ) ^ 2 * c) ≤ (1 - s) ^ 2 / (s * c) := by
  have hn₀ : n ≠ 0 := by omega
  have vk : volume P.K = 1 := by
    simpa only [Measure.real, ENNReal.ofReal_toReal P.compactK.measure_lt_top.ne,
      ENNReal.ofReal_one] using congrArg ENNReal.ofReal hK
  have vl : volume P.L = 1 := by
    simpa only [Measure.real, ENNReal.ofReal_toReal P.compactL.measure_lt_top.ne,
      ENNReal.ofReal_one] using congrArg ENNReal.ofReal hL
  refine ⟨least_asymmetry P.compactK.measurableSet P.compactL.measurableSet vk vl P.maximum, ?_⟩
  unfold Bound at hd
  rw [hK, hL, one_mul, Real.one_rpow] at hd
  have hs := Real.rpow_pos_of_pos P.posM (n : ℝ)⁻¹
  have hs₁ := Real.rpow_le_one P.posM.le (P.max_le.1.trans_eq hK)
    (by positivity : 0 ≤ (n : ℝ)⁻¹)
  have ha : 2 * (1 - P.M) = 2 * (1 - (P.M ^ (n : ℝ)⁻¹) ^ n) := by
    rw [Real.rpow_inv_natCast_pow P.posM.le hn₀]
  have hs' := stability_wulff hn hs hs₁ ha hd hq
    ((Real.rpow_inv_natCast_pow P.posSum.le hn₀).le.trans hm)
  rw [(perimeter_coefficient hn).1] at hs'
  exact hs'

/-- The deficit bound with the coefficient multiplying the perimeter
excess, in a form that does not divide by the coefficient. -/
theorem perimeter_gap (hn : 2 ≤ n) (hd : P.Bound)
    (hK : volume.real P.K = 1) (hL : volume.real P.L = 1)
    {q : ℝ} (hq : 1 ≤ q) (hm : volume.real (P.K + P.L) ≤ (1 + q) ^ n - q ^ n + 1) :
    let s := P.M ^ (n : ℝ)⁻¹
    (1 - s) ^ 2 / s ≤ (1 - 1 / (2 : ℝ) ^ (n - 1)) * (q - 1) := by
  have h := (P.perimeter hn hd hK hL hq hm).2.1
  rw [← div_div] at h
  exact ((div_le_iff₀ (perimeter_coefficient hn).2).mp h).trans_eq (mul_comm _ _)

end Dar.Bodies
