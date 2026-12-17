module

public import Dar.Conclusion

@[expose] public section

/-!
# Weighted stability for bodies of equal volume

The implication in Corollary 1.5 uses Dar's inequality only in the
given dimension. A common dilation normalizes both volumes and takes
the optimizing translation back to the original coordinates.
-/

open MeasureTheory Set
open scoped Pointwise symmDiff

namespace Dar.Bodies

variable {n : ℕ} {t ε : ℝ}

/-- The unit-volume estimate, by interpolation between the first body
and the Minkowski sum. -/
theorem weighted_unit (P : Bodies n) (hn : 0 < n) (dar : ∀ Q : Bodies n, Q.Bound)
    (hK : volume.real P.K = 1) (hL : volume.real P.L = 1)
    (ht : 0 < t) (ht' : t ≤ 1/2) (he : 0 ≤ ε)
    (hvol : volume.real ((1-t) • P.K + t • P.L) ≤ 1 + ε) :
    ∃ z : Space n, volume.real (P.K ∆ shift z P.L) ≤
      2 * Real.sqrt n * Real.sqrt (ε / t) := by
  have hnR : 0 < (n : ℝ) := by positivity
  let s := P.M ^ (n : ℝ)⁻¹
  have hs : 0 < s := Real.rpow_pos_of_pos P.posM _
  have hs₁ : s ≤ 1 := Real.rpow_le_one P.posM.le (P.max_le.1.trans_eq hK) (by positivity)
  have hD : s + 1 / s ≤ radius volume n (P.K + P.L) := by
    have hd := dar P
    rw [Bound, hK, hL, one_mul, Real.one_rpow] at hd
    exact hd
  have ht₂ : t ≤ 1 - t := by linarith
  let S := (1 - t) • P.K + t • P.L
  let d := radius volume n S
  have hi : 1 - 2 * min t (1 - t) + min t (1 - t) * radius volume n (P.K + P.L) ≤ d := by
    have hb := interpolate_of_dar hn dar P (1 - t - t) t (sub_nonneg.mpr ht₂) ht.le
    have hunit : radius volume n P.K = 1 := by rw [radius, hK, Real.one_rpow]
    rw [hunit, mul_one, ← split_sum P.convexK ht.le ht₂] at hb
    rw [min_eq_left ht₂, show 1 - 2*t = 1 - t - t by ring]
    exact hb
  have hdε : (n : ℝ) * (d - 1) ≤ ε := by
    have hdp : d ^ n = volume.real S := Real.rpow_inv_natCast_pow measureReal_nonneg hn.ne'
    have hdn : 0 ≤ d := Real.rpow_nonneg measureReal_nonneg _
    have hlin := one_add_mul_le_pow (show -2 ≤ d - 1 by linarith) n
    rw [show 1 + (d - 1) = d by ring, hdp] at hlin
    exact le_of_add_le_add_left (hlin.trans hvol)
  obtain ⟨z, hz⟩ := (least_asymmetry P.compactK.measurableSet P.compactL.measurableSet
    ((ENNReal.toReal_eq_one_iff _).mp hK) ((ENNReal.toReal_eq_one_iff _).mp hL) P.maximum).1
  let A := volume.real (P.K ∆ shift z P.L)
  have hA : A = 2 * (1 - s ^ n) := by
    rw [show s ^ n = P.M from Real.rpow_inv_natCast_pow P.posM.le hn.ne']
    exact hz
  have hb := stability_weighted hn hs hs₁ hA ht.le (by linarith) hD hi
  rw [min_eq_left ht₂, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hb
  refine ⟨z, ?_⟩
  change A ≤ _
  rw [mul_assoc, ← Real.sqrt_mul hnR.le, ← mul_div_assoc]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, le_div_iff₀ ht]
  nlinarith only [hb, mul_le_mul_of_nonneg_left hdε hnR.le]

/-- Corollary 1.5, with the common volume retained on both sides. -/
theorem weighted_stability (P : Bodies n) (hn : 0 < n) (dar : ∀ Q : Bodies n, Q.Bound)
    (heq : volume.real P.K = volume.real P.L)
    (ht : 0 < t) (ht' : t ≤ 1/2) (he : 0 ≤ ε)
    (hvol : volume.real ((1-t) • P.K + t • P.L) ≤ (1 + ε) * volume.real P.K) :
    ∃ z : Space n, volume.real (P.K ∆ shift z P.L) ≤
      2 * Real.sqrt n * Real.sqrt (ε / t) * volume.real P.K := by
  let a := radius volume n P.K
  have hK := P.posM.trans_le P.max_le.1
  have ha : 0 < a := Real.rpow_pos_of_pos hK _
  have haN : a ^ n = volume.real P.K := Real.rpow_inv_natCast_pow hK.le hn.ne'
  have hiK : (interior (a⁻¹ • P.K)).Nonempty := by
    rw [interior_smul₀ (inv_pos.mpr ha).ne']
    exact P.intK.smul_set
  have hiL : (interior (a⁻¹ • P.L)).Nonempty := by
    rw [interior_smul₀ (inv_pos.mpr ha).ne']
    exact P.intL.smul_set
  let Q := ofSets _ _ (P.compactK.smul a⁻¹) (P.compactL.smul a⁻¹)
    (P.convexK.smul a⁻¹) (P.convexL.smul a⁻¹) hiK hiL
  have hX : a • Q.K = P.K := smul_inv_smul₀ ha.ne' P.K
  have hY : a • Q.L = P.L := smul_inv_smul₀ ha.ne' P.L
  have hx : volume.real Q.K = 1 := by
    apply mul_left_cancel₀ hK.ne'
    rw [mul_one, ← haN, ← volume_real_dilate _ ha.le, hX, haN]
  have hy : volume.real Q.L = 1 := by
    apply mul_left_cancel₀ hK.ne'
    rw [mul_one, ← haN, ← volume_real_dilate _ ha.le, hY, haN, heq]
  have hv : volume.real ((1-t) • Q.K + t • Q.L) ≤ 1 + ε := by
    apply le_of_mul_le_mul_left _ hK
    rw [← haN, ← volume_real_dilate _ ha.le, smul_add, smul_comm a (1-t),
      smul_comm a t, hX, hY, haN, mul_comm (volume.real P.K)]
    exact hvol
  obtain ⟨z, hz⟩ := Q.weighted_unit hn dar hx hy ht ht' he hv
  have hz' : a • shift z Q.L = shift (a • z) P.L := by
    rw [← hY]
    change (fun y => a • y) '' ((fun y => z + y) '' Q.L) =
      (fun y => a • z + y) '' ((fun y => a • y) '' Q.L)
    rw [image_image, image_image]
    simp only [smul_add]
  refine ⟨a • z, ?_⟩
  have hv' := mul_le_mul_of_nonneg_left hz (pow_pos ha n).le
  rw [← volume_real_dilate _ ha.le, smul_set_symmDiff₀ ha.ne', hX, hz',
    haN, mul_comm (volume.real P.K)] at hv'
  exact hv'

/-- The unconditional planar form of Corollary 1.5. -/
theorem planar_weighted_stability (P : Bodies 2)
    (heq : volume.real P.K = volume.real P.L)
    (ht : 0 < t) (ht' : t ≤ 1/2) (he : 0 ≤ ε)
    (hvol : volume.real ((1-t) • P.K + t • P.L) ≤ (1 + ε) * volume.real P.K) :
    ∃ z : Space 2, volume.real (P.K ∆ shift z P.L) ≤
      2 * Real.sqrt 2 * Real.sqrt (ε / t) * volume.real P.K := by
  simpa only [Nat.cast_ofNat] using P.weighted_stability (by decide) planar heq ht ht' he hvol

end Dar.Bodies
