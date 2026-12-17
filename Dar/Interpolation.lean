module

public import Dar.Attainment
public import Dar.Dilation

@[expose] public section

/-!
# Interpolation directly from Dar's inequality

Dar's inequality for every pair in a fixed dimension supplies the
Brunn–Minkowski step for different volumes, including zero coefficients.
-/

open MeasureTheory Set
open scoped Pointwise

namespace Dar

variable {n : ℕ}

theorem radius_dilate (hn : 0 < n) (K : Set (Space n)) {t : ℝ} (ht : 0 ≤ t) :
    radius volume n (t • K) = t * radius volume n K := by
  unfold radius
  rw [volume_real_dilate K ht, Real.mul_rpow (pow_nonneg ht _) measureReal_nonneg,
    Real.pow_rpow_inv_natCast ht hn.ne']

theorem Bodies.bm_of_bound (P : Bodies n) (dar : P.Bound) :
    radius volume n P.K + radius volume n P.L ≤ radius volume n (P.K + P.L) := by
  have hK := P.posM.trans_le P.max_le.1
  have hL := P.posM.trans_le P.max_le.2
  have hroot : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have ha := Real.rpow_le_rpow P.posM.le P.max_le.1 hroot
  have hb := Real.rpow_le_rpow P.posM.le P.max_le.2 hroot
  have hm := Real.rpow_pos_of_pos P.posM (n : ℝ)⁻¹
  unfold Bound at dar
  rw [Real.mul_rpow hK.le hL.le] at dar
  refine le_trans ?_ dar
  unfold radius
  rw [← sub_le_iff_le_add', le_div_iff₀ hm]
  linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

/-- Fixed dimension, with no assumption of a separate interpolation theorem. -/
theorem interpolate_of_dar (hn : 0 < n) (dar : ∀ Q : Bodies n, Q.Bound)
    (P : Bodies n) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u * radius volume n P.K + v * radius volume n (P.K + P.L) ≤
      radius volume n (u • P.K + v • (P.K + P.L)) := by
  have hi : (interior (P.K + P.L)).Nonempty :=
    (P.intK.add P.intL).mono
      (interior_maximal (add_subset_add interior_subset interior_subset) isOpen_interior.add_right)
  rw [← radius_dilate hn _ hu, ← radius_dilate hn _ hv]
  rcases hu.eq_or_lt with rfl | hu
  · rw [zero_smul_set (P.intK.mono interior_subset), zero_add,
      show radius volume n (0 : Set (Space n)) = 0 by
        rw [← zero_smul_set (α := ℝ) (P.intK.mono interior_subset),
          radius_dilate hn _ le_rfl, zero_mul], zero_add]
  rcases hv.eq_or_lt with rfl | hv
  · rw [zero_smul_set (hi.mono interior_subset), add_zero,
      show radius volume n (0 : Set (Space n)) = 0 by
        rw [← zero_smul_set (α := ℝ) (hi.mono interior_subset),
          radius_dilate hn _ le_rfl, zero_mul], add_zero]
  have hu' : (interior (u • P.K)).Nonempty := by
    rw [interior_smul₀ hu.ne']
    exact P.intK.smul_set
  have hv' : (interior (v • (P.K + P.L))).Nonempty := by
    rw [interior_smul₀ hv.ne']
    exact hi.smul_set
  let Q := Bodies.ofSets _ _ (P.compactK.smul u) ((P.compactK.add P.compactL).smul v)
    (P.convexK.smul u) ((P.convexK.add P.convexL).smul v) hu' hv'
  exact Q.bm_of_bound (dar Q)

end Dar
