module

public import Dar.DivisionBasic
public import TauCeti.Analysis.Convex.Measure

@[expose] public section

/-!
# The distribution of height

An affine hyperplane has zero volume. Consequently the volume below a
moving plane is continuous and the volume of a strip is the increment
of this function. At an interior height every strip to the right has
positive volume, however small its width.
-/

open Filter MeasureTheory Set
open scoped Pointwise Topology ENNReal

namespace Dar.Division

variable {j : ℕ} {X Y : Set (ℝ × Space j)} {a b c d : ℝ}

theorem null_level (a : ℝ) :
    volume (Prod.fst ⁻¹' ({a} : Set ℝ) : Set (ℝ × Space j)) = 0 := by
  have he : (Prod.fst ⁻¹' ({a} : Set ℝ) : Set (ℝ × Space j)) =
      ({a} : Set ℝ) ×ˢ (univ : Set (Space j)) := by ext; simp
  rw [he, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

def below (X : Set (ℝ × Space j)) (t : ℝ) := X ∩ Prod.fst ⁻¹' Iic t

noncomputable def F (X : Set (ℝ × Space j)) (t : ℝ) := volume.real (below X t)

theorem compact_below (hx : IsCompact X) (t : ℝ) : IsCompact (below X t) :=
  hx.inter_right (isClosed_Iic.preimage continuous_fst)

theorem monotone_F (hx : IsCompact X) : Monotone (F X) := by
  intro s t h
  exact measureReal_mono (fun _ hp => ⟨hp.1, le_trans hp.2 h⟩)
    (compact_below hx t).measure_lt_top.ne

theorem continuous_F (hx : IsCompact X) : Continuous (F X) := by
  let f := fun a => (below X a).indicator (1 : ℝ × Space j → ℝ)
  have he : F X = fun a => ∫ y, f a y := by
    funext a
    exact (integral_indicator_one (compact_below hx a).measurableSet).symm
  have hi : Integrable (X.indicator (1 : ℝ × Space j → ℝ)) volume :=
    (integrable_indicator_iff hx.measurableSet).mpr (integrableOn_const hx.measure_lt_top.ne)
  rw [he, continuous_iff_continuousAt]
  intro t
  refine continuousAt_of_dominated ?_ ?_ hi ?_
  · exact Eventually.of_forall fun s =>
      (measurable_one.indicator (compact_below hx s).measurableSet).aestronglyMeasurable
  · refine Eventually.of_forall fun s => Eventually.of_forall fun y => ?_
    by_cases h : y ∈ below X s
    · simp [f, h, h.1]
    · by_cases hy : y ∈ X <;> simp [f, h, hy]
  · have hne : ∀ᵐ y : ℝ × Space j ∂volume, y.1 ≠ t := by
      rw [ae_iff]
      simp only [not_not]
      exact measure_mono_null (fun _ h => h) (null_level t)
    filter_upwards [hne] with y hy
    refine ContinuousAt.congr (continuousAt_const (y := f t y)) ?_
    rcases hy.lt_or_gt with h | h
    · filter_upwards [lt_mem_nhds h] with s hs
      by_cases hyX : y ∈ X
      · exact (indicator_of_mem (show y ∈ below X t from ⟨hyX, h.le⟩) _).trans
          (indicator_of_mem (show y ∈ below X s from ⟨hyX, hs.le⟩) _).symm
      · simp [f, below, hyX]
    · filter_upwards [gt_mem_nhds h] with s hs
      simp [f, below, not_le.mpr h, not_le.mpr hs]

theorem volume_W (hx : IsCompact X) (hab : a ≤ b) :
    volume.real (W X a b) = F X b - F X a := by
  have hu : below X a ∪ W X a b = below X b := by
    ext p
    simp only [below, W, mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, mem_union]
    grind
  have hi : volume (below X a ∩ W X a b) = 0 := by
    refine measure_mono_null ?_ (null_level a)
    intro p hp
    exact le_antisymm hp.1.2 hp.2.2.1
  have h := measureReal_union_add_inter (μ := volume) (compact_W hx a b).measurableSet
    (compact_below hx a).measure_lt_top.ne (compact_W hx a b).measure_lt_top.ne
  rw [hu, show volume.real (below X a ∩ W X a b) = 0 by simp [Measure.real, hi]] at h
  unfold F
  linarith

theorem add_W (hx : IsCompact X) (hab : a ≤ b) (hbc : b ≤ c) :
    volume.real (W X a b) + volume.real (W X b c) = volume.real (W X a c) := by
  rw [volume_W hx hab, volume_W hx hbc, volume_W hx (hab.trans hbc)]
  ring

theorem full_W (hs : ∀ p ∈ X, p.1 ∈ Icc a b) : W X a b = X :=
  inter_eq_self_of_subset_left (fun p hp => hs p hp)

theorem positive_interior (cx : Convex ℝ X) (hv : 0 < volume.real X) :
    (interior X).Nonempty := by
  apply Set.nonempty_iff_ne_empty.mpr
  intro h
  let : (volume : Measure (ℝ × Space j)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hz : volume X = 0 := cx.addHaar_eq_zero_iff_interior_eq_empty.mpr h
  exact hv.ne' (by simp [Measure.real, hz])

theorem positive_volume (hx : IsCompact X) (hi : (interior X).Nonempty) :
    0 < volume.real X :=
  ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hi).ne'
    hx.measure_lt_top.ne

theorem height_bounds (hx : IsCompact X) (hi : (interior X).Nonempty) :
    ∃ l r : ℝ, l < r ∧ ∀ p ∈ X, p.1 ∈ Icc l r := by
  obtain ⟨u, _, hu⟩ := hx.exists_isMinOn (hi.mono interior_subset) continuous_fst.continuousOn
  obtain ⟨v, hv, hv'⟩ := hx.exists_isMaxOn (hi.mono interior_subset) continuous_fst.continuousOn
  exact ⟨u.1 - 1, v.1, (sub_lt_self _ zero_lt_one).trans_le (hu hv),
    fun _ hp => ⟨(sub_le_self _ zero_le_one).trans (hu hp), hv' hp⟩⟩

theorem F_endpoints (hx : IsCompact X) (hab : a ≤ b) (hs : ∀ p ∈ X, p.1 ∈ Icc a b) :
    F X a = 0 ∧ F X b = volume.real X := by
  have hb : below X b = X := inter_eq_self_of_subset_left fun p hp => (hs p hp).2
  have ha := volume_W hx hab
  rw [full_W hs, F, hb] at ha
  exact ⟨by linarith, congrArg volume.real hb⟩

end Dar.Division
