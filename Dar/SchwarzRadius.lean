module

public import Dar.SchwarzFiber

@[expose] public section

/-!
# Volume radii of parallel sections

The Brunn–Minkowski inequality for nonempty compact sets gives the
required estimate even when one of the sections has zero volume.
-/

open MeasureTheory Set Metric Module Filter
open scoped Pointwise Topology

namespace Dar.Schwarz

open Competitor

variable {n : ℕ} {W : Submodule ℝ (E n)} {A B D : Set W} {X : Set (E n)}

theorem unit_volume_pos (W : Submodule ℝ (E n)) :
    0 < volume.real (closedBall (0 : W) 1) :=
  ENNReal.toReal_pos (measure_closedBall_pos volume _ zero_lt_one).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne

theorem volumeRadius_nonneg (W : Submodule ℝ (E n)) (A : Set W) : 0 ≤ volumeRadius W A :=
  Real.rpow_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg) _

theorem fiberRadius_nonneg (W : Submodule ℝ (E n)) (X : Set (E n)) (x : Wᗮ) :
    0 ≤ fiberRadius W X x := volumeRadius_nonneg W _

theorem volumeRadius_pow (hdim : 0 < finrank ℝ W) (A : Set W) :
    volumeRadius W A ^ finrank ℝ W = volume.real A / volume.real (closedBall (0 : W) 1) :=
  Real.rpow_inv_natCast_pow (div_nonneg measureReal_nonneg measureReal_nonneg) hdim.ne'

theorem volume_ball_radius (hdim : 0 < finrank ℝ W) (A : Set W) :
    volume.real (closedBall (0 : W) (volumeRadius W A)) = volume.real A := by
  rw [Measure.addHaar_real_closedBall' volume _ (volumeRadius_nonneg W A),
    volumeRadius_pow hdim,div_mul_cancel₀ _ (unit_volume_pos W).ne']

theorem volumeRadius_mono (hD : IsCompact D) (hsub : A ⊆ D) :
    volumeRadius W A ≤ volumeRadius W D :=
  Real.rpow_le_rpow (div_nonneg measureReal_nonneg measureReal_nonneg)
    (div_le_div_of_nonneg_right (measureReal_mono hsub hD.measure_lt_top.ne)
      measureReal_nonneg) (by positivity)

theorem volumeRadius_smul (hdim : 0 < finrank ℝ W) (A : Set W) {a : ℝ} (ha : 0 ≤ a) :
    volumeRadius W (a • A) = a * volumeRadius W A := by
  have hv : volume.real (a • A) = a ^ finrank ℝ W * volume.real A := by
    rw [Measure.real,Measure.addHaar_smul_of_nonneg volume ha,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg ha _)]
    rfl
  unfold volumeRadius
  rw [hv,mul_div_assoc,Real.mul_rpow (pow_nonneg ha _)
    (div_nonneg measureReal_nonneg measureReal_nonneg),Real.pow_rpow_inv_natCast ha hdim.ne']

/-- Brunn–Minkowski with the unit ball normalization. -/
theorem volumeRadius_add (hdim : 0 < finrank ℝ W) (ha : IsCompact A) (hb : IsCompact B)
    (hna : A.Nonempty) (hnb : B.Nonempty) :
    volumeRadius W A + volumeRadius W B ≤ volumeRadius W (A+B) := by
  have hbm := TauCeti.volume_real_rpow_add_volume_real_rpow_le hdim.ne' hna hnb
    hb.measurableSet.nullMeasurableSet (ha.add hb).measure_lt_top.ne
  unfold volumeRadius
  simp only [Real.div_rpow measureReal_nonneg measureReal_nonneg,← add_div]
  exact div_le_div_of_nonneg_right hbm (Real.rpow_nonneg measureReal_nonneg _)

theorem volumeRadius_combination (hdim : 0 < finrank ℝ W) (hA : IsCompact A) (hB : IsCompact B)
    (hD : IsCompact D) (hna : A.Nonempty) (hnb : B.Nonempty)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hsub : a • A + b • B ⊆ D) :
    a * volumeRadius W A + b * volumeRadius W B ≤ volumeRadius W D := by
  rw [← volumeRadius_smul hdim A ha,← volumeRadius_smul hdim B hb]
  exact (volumeRadius_add hdim (hA.smul a) (hB.smul b) hna.smul_set hnb.smul_set).trans
    (volumeRadius_mono hD hsub)

/-- Upper semicontinuity holds at degenerate boundary sections as well. -/
theorem upperSemicontinuous_fiberRadius (hdim : 0 < finrank ℝ W) (hX : IsCompact X) :
    UpperSemicontinuous (fiberRadius W X) := by
  intro x b hb
  have hb' : 0 < b := (fiberRadius_nonneg _ _ _).trans_lt hb
  have hpow := pow_lt_pow_left₀ hb (fiberRadius_nonneg _ _ _) hdim.ne'
  rw [fiberRadius,volumeRadius_pow hdim,div_lt_iff₀ (unit_volume_pos W)] at hpow
  filter_upwards [upperSemicontinuous_fiber_volume W hX x _ hpow] with z hz
  apply lt_of_pow_lt_pow_left₀ (finrank ℝ W) hb'.le
  rw [fiberRadius,volumeRadius_pow hdim,div_lt_iff₀ (unit_volume_pos W)]
  exact hz

end Dar.Schwarz
