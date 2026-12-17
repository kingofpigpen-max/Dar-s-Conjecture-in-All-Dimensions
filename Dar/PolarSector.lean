/-
The polar decomposition argument adapts Mathlib's HaarToSphere.lean.
Copyright (c) 2023 Yury Kudryashov. Released under the Apache 2.0 license.
Modified here for homogeneous Monge–Ampère measures.
-/
module

public import Dar.PolarSubgradient
import Mathlib.Algebra.Order.Field.Pointwise

@[expose] public section

/-!
# Angular comparison of homogeneous Monge–Ampère measures

On a sector the radial factor depends only on the dimension. A comparison
of the angular measures thus extends to arbitrary Borel sets.
-/

open MeasureTheory Set Metric ConvexBody Convex TauCeti Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Rolling
open Competitor

variable {n : ℕ} {K : ConvexBody (E n)}

open MeasureTheory.Measure MeasurableSpace

noncomputable def sector (s : Set (U n)) (r : ℝ) : Set (E n) :=
  Ioo (0 : ℝ) r • (Subtype.val '' s)

theorem sector_measurable {s : Set (U n)} (hs : MeasurableSet s) :
    MeasurableSet (sector s 1) := by
  let r : Ioi (0 : ℝ) := ⟨1,one_pos⟩
  have e : Subtype.val '' (homeomorphUnitSphereProd (E n) ⁻¹' s ×ˢ Iio r) = sector s r.val := by
    unfold sector
    rw [← image2_smul, image2_image_right, ← Homeomorph.image_symm, image_image,
      ← image_subtype_val_Ioi_Iio, image2_image_left, image2_swap, ← image_prod]
    rfl
  rw [show sector s 1 = _ from e.symm]
  exact (MeasurableEmbedding.subtype_coe (measurableSet_singleton _).compl).measurableSet_image'
    ((homeomorphUnitSphereProd (E n)).measurable (hs.prod measurableSet_Iio))

theorem spherical_sector {s : Set (U n)} (hs : MeasurableSet s) {r : ℝ} (hr : 0 < r) :
    (n : ℝ≥0∞) * volume (sector s r) =
      ENNReal.ofReal (r ^ n) * (volume : Measure (E n)).toSphere s := by
  have he : Ioo (0 : ℝ) r = r • Ioo (0 : ℝ) 1 := by simp [LinearOrderedField.smul_Ioo hr]
  rw [sector,he,smul_assoc, Measure.addHaar_smul_of_nonneg _ hr.le, toSphere_apply' _ hs]
  simp [E, mul_left_comm]

variable [Nonempty (Fin n)]

private theorem MA_polar (hK : (0 : E n) ∈ interior (K : Set (E n)))
    [IsFiniteMeasure (MA K).toSphere] :
    MeasurePreserving (homeomorphUnitSphereProd (E n)) ((MA K).comap (↑))
      ((MA K).toSphere.prod (volumeIoiPow (Module.finrank ℝ (E n) - 1))) := by
  refine ⟨(homeomorphUnitSphereProd (E n)).measurable, .symm ?_⟩
  refine prod_eq_generateFrom generateFrom_measurableSet
    ((borel_eq_generateFrom_Iio _).symm.trans BorelSpace.measurable_eq.symm)
    isPiSystem_measurableSet isPiSystem_Iio
    (MA K).toSphere.toFiniteSpanningSetsIn (finiteSpanningSetsIn_volumeIoiPow_range_Iio _)
    fun s hs ↦ forall_mem_range.2 fun r ↦ ?_
  have he : Ioo (0 : ℝ) r = r.1 • Ioo (0 : ℝ) 1 := by simp [LinearOrderedField.smul_Ioo r.2.out]
  have hpos : 0 < Module.finrank ℝ (E n) := Module.finrank_pos
  have hd := MA_scaled hK r.2.out (sector_measurable hs)
  unfold sector at hd
  rw [(Homeomorph.measurableEmbedding _).map_apply, toSphere_apply' _ hs, volumeIoiPow_apply_Iio,
    comap_subtype_coe_apply (measurableSet_singleton _).compl, toSphere_apply_aux, he,
    smul_assoc, hd, Nat.sub_add_cancel hpos,
    Nat.cast_pred hpos, sub_add_cancel, mul_right_comm, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul, mul_div_cancel₀]
  exacts [(Nat.cast_pos.2 hpos).ne', Nat.cast_nonneg _]

private theorem MA_prod_apply (hK : (0 : E n) ∈ interior (K : Set (E n)))
    [IsFiniteMeasure (MA K).toSphere] (s : Set (E n)) :
    ((MA K).toSphere.prod (volumeIoiPow (Module.finrank ℝ (E n) - 1)))
        (homeomorphUnitSphereProd (E n) '' (Subtype.val ⁻¹' s)) = MA K s := by
  rw [← (MA_polar hK).map_eq, (Homeomorph.measurableEmbedding _).map_apply,
    Set.preimage_image_eq _ (Homeomorph.injective _),
    comap_subtype_coe_apply (measurableSet_singleton _).compl, image_preimage_eq_inter_range,
    Subtype.range_coe, ← sdiff_eq, measure_sdiff_null (MA_zero hK)]

theorem lift_comparison {Z : ConvexBody (E n)} {c : ℝ≥0∞}
    (hK : (0 : E n) ∈ interior (K : Set (E n))) (hZ : (0 : E n) ∈ interior (Z : Set (E n)))
    [IsFiniteMeasure (MA K).toSphere] [IsFiniteMeasure (MA Z).toSphere]
    (h : c • (MA Z).toSphere ≤ (MA K).toSphere) : c • MA Z ≤ MA K := by
  have hl := Measure.prod_mono h (le_refl (volumeIoiPow (Module.finrank ℝ (E n) - 1)))
  rw [Measure.prod_smul_left] at hl
  refine Measure.le_intro fun s _ _ => ?_
  rw [smul_apply, ← MA_prod_apply hZ, ← MA_prod_apply hK]
  exact hl _

end Dar.Rolling
