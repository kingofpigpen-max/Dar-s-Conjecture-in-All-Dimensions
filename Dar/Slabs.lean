module

public import Dar.Bodies
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-!
# Horizontal sections in a product space

Coordinates are chosen so the cutting direction is the first coordinate.
The slab is half open to agree with the interval integral convention.
-/

open MeasureTheory Set
open scoped Pointwise

namespace Dar

variable {j : ℕ}

/-- Translated overlap of the two slices at height t. -/
noncomputable def sectionArea (X Y : Set (ℝ × Space j)) (t : ℝ) (z : Space j) : ℝ :=
  volume.real ((Prod.mk t ⁻¹' X) ∩ shift z (Prod.mk t ⁻¹' Y))

def slab (X : Set (ℝ × Space j)) (a c : ℝ) := X ∩ Prod.fst ⁻¹' Ioc a c

private theorem measurable_slab {X : Set (ℝ × Space j)} (hx : IsCompact X) (a c : ℝ) :
    MeasurableSet (slab X a c) :=
  hx.measurableSet.inter (measurable_fst measurableSet_Ioc)

/-- Cavalieri's formula for an arbitrary horizontal translation of a slab. -/
theorem slab_volume {X Y : Set (ℝ × Space j)} (hx : IsCompact X) (hy : IsCompact Y)
    {a c : ℝ} (hac : a ≤ c) (z : Space j) :
    volume.real (slab X a c ∩ shift (0,z) (slab Y a c)) =
      ∫ t in a..c, sectionArea X Y t z := by
  let S := slab X a c ∩ shift (0,z) (slab Y a c)
  have hs : MeasurableSet S := by
    unfold S
    rw [shift, image_add_left]
    exact (measurable_slab hx a c).inter
      ((measurable_slab hy a c).preimage (measurable_const_add _))
  have hf : volume S < ⊤ :=
    lt_of_le_of_lt (measure_mono (show S ⊆ X from fun _ h => h.1.1)) hx.measure_lt_top
  have hint : Integrable (S.indicator (1 : ℝ × Space j → ℝ)) volume :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hf.ne)
  change volume.real S = _
  rw [← integral_indicator_one hs, Measure.volume_eq_prod, integral_prod _ hint,
    intervalIntegral.integral_of_le hac, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with t
  have he : (∫ y, S.indicator (1 : ℝ × Space j → ℝ) (t, y)) =
      volume.real (Prod.mk t ⁻¹' S) :=
    integral_indicator_one (hs.preimage (measurable_const.prodMk measurable_id))
  rw [he]
  by_cases h : t ∈ Ioc a c
  · rw [indicator_of_mem h]
    unfold sectionArea
    congr 1
    ext y
    simp [S, slab, shift, image_add_left, h]
  · rw [indicator_of_notMem h]
    have he' : Prod.mk t ⁻¹' S = ∅ := by
      ext y
      simp [S, slab, h]
    simp [he']

end Dar
