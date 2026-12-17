module

public import Dar.Bodies

@[expose] public section

/-!
# Attainment of the maximum overlap

For compact K and L, the overlap function has open strict sublevel sets.
Indeed, if an open U contains K ∩ (z + L), the translations for which the
intersection escapes U form the compact set (K ∖ U) − L. Outer regularity
then gives the assertion. Compactness of K − L yields a maximizing translate.
Nonempty interiors give positivity of both the maximum and the volume of K + L.
-/

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace Dar.Bodies

variable {n : ℕ} {K L : Set (Space n)}

private theorem compact_difference (k : IsCompact K) (l : IsCompact L) :
    IsCompact (K - L) := by
  rw [sub_eq_add_neg]
  exact k.add l.neg

/-- Upper semicontinuity of translated overlap in the extended nonnegative reals. -/
theorem isOpen_overlap_lt (k : IsCompact K) (l : IsCompact L) (r : ℝ≥0∞) :
    IsOpen {z : Space n | volume (K ∩ shift z L) < r} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro z hz
  obtain ⟨U, hsub, ho, hr⟩ := (K ∩ shift z L).exists_isOpen_lt_of_lt r
    (show volume (K ∩ shift z L) < r from hz)
  refine ⟨((K \ U) - L)ᶜ, ?_, (compact_difference (k.diff ho) l).isClosed.isOpen_compl, ?_⟩
  · intro w hw
    refine lt_of_le_of_lt (measure_mono ?_) hr
    rintro x ⟨hx, y, hy, rfl⟩
    by_contra h
    exact hw ⟨w + y, ⟨hx, h⟩, y, hy, add_sub_cancel_right w y⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact hx.2 (hsub ⟨hx.1, y, hy, sub_add_cancel x y⟩)

/-- A maximizing translate exists even if the maximum is zero. -/
theorem exists_maximizer (k : IsCompact K) (l : IsCompact L) :
    ∃ z : Space n, ∀ w : Space n, volume (K ∩ shift w L) ≤ volume (K ∩ shift z L) := by
  let f := fun z : Space n => volume (K ∩ shift z L)
  let U := fun w : Space n => {z : Space n | f z < f w}
  have hdir : Directed (· ⊆ ·) U := by
    intro u v
    rcases le_total (f u) (f v) with h | h
    · exact ⟨v, fun _ h' => lt_of_lt_of_le h' h, Subset.rfl⟩
    · exact ⟨u, Subset.rfl, fun _ h' => lt_of_lt_of_le h' h⟩
  by_contra! h
  have hcover : K - L ⊆ ⋃ w, U w := fun z _ => mem_iUnion.mpr (h z)
  obtain ⟨w, hw⟩ := (compact_difference k l).elim_directed_cover U
    (fun w => isOpen_overlap_lt k l (f w)) hcover hdir
  -- A better translate has positive overlap, hence belongs to K − L.
  obtain ⟨z, hz⟩ := h w
  obtain ⟨x, hx, y, hy, rfl⟩ := nonempty_of_measure_ne_zero (ne_of_gt (bot_le.trans_lt hz))
  have hmem : z ∈ K - L := ⟨z + y, hx, y, hy, add_sub_cancel_right z y⟩
  exact (not_lt_of_ge hz.le) (hw hmem)

/-- Align two interior points to obtain an open subset of the intersection. -/
theorem exists_positive_overlap (ik : (interior K).Nonempty) (il : (interior L).Nonempty) :
    ∃ z : Space n, 0 < volume (K ∩ shift z L) := by
  obtain ⟨x, hx⟩ := ik
  obtain ⟨y, hy⟩ := il
  let z := x - y
  let U := interior K ∩ (fun t : Space n => -z + t) ⁻¹' interior L
  have ho : IsOpen U :=
    isOpen_interior.inter (isOpen_interior.preimage (continuous_const.add continuous_id))
  have hxU : x ∈ U := by
    refine ⟨hx, ?_⟩
    change -z + x ∈ interior L
    simpa only [z, neg_sub, sub_add_cancel] using hy
  have hsub : U ⊆ K ∩ shift z L := by
    rw [shift, image_add_left]
    exact inter_subset_inter interior_subset (preimage_mono interior_subset)
  exact ⟨z, (ho.measure_pos volume ⟨x, hxU⟩).trans_le (measure_mono hsub)⟩

/-- The maximum of the real volumes is attained and positive. -/
theorem exists_positive_maximum (k : IsCompact K) (l : IsCompact L)
    (ik : (interior K).Nonempty) (il : (interior L).Nonempty) :
    ∃ M : ℝ, IsGreatest (range fun z => volume.real (K ∩ shift z L)) M ∧ 0 < M := by
  obtain ⟨z, hz⟩ := exists_maximizer k l
  have hfin : volume (K ∩ shift z L) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt k.measure_lt_top).ne
  refine ⟨volume.real (K ∩ shift z L), ⟨⟨z, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact ENNReal.toReal_mono hfin (hz w)
  · obtain ⟨w, hw⟩ := exists_positive_overlap ik il
    exact ENNReal.toReal_pos (hw.trans_le (hz w)).ne' hfin

/-- The sum contains a translate of L and is compact. -/
theorem sum_volume_pos (k : IsCompact K) (l : IsCompact L)
    (ik : (interior K).Nonempty) (il : (interior L).Nonempty) :
    0 < volume.real (K + L) := by
  obtain ⟨x, hx⟩ := ik
  have hsub : shift x L ⊆ K + L := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨x, interior_subset hx, y, hy, rfl⟩
  have hv : volume (shift x L) = volume L := by rw [shift, image_add_left, measure_preimage_add]
  have hpos : 0 < volume (shift x L) := by
    rw [hv]
    exact Measure.measure_pos_of_nonempty_interior volume il
  exact ENNReal.toReal_pos (hpos.trans_le (measure_mono hsub)).ne' (k.add l).measure_lt_top.ne

/-- Construct a pair from the usual definition of a convex body. -/
noncomputable def ofSets (K L : Set (Space n)) (k : IsCompact K) (l : IsCompact L)
    (ck : Convex ℝ K) (cl : Convex ℝ L) (ik : (interior K).Nonempty)
    (il : (interior L).Nonempty) : Bodies n where
  K := K
  L := L
  compactK := k
  compactL := l
  convexK := ck
  convexL := cl
  intK := ik
  intL := il
  M := (exists_positive_maximum k l ik il).choose
  maximum := (exists_positive_maximum k l ik il).choose_spec.1
  posM := (exists_positive_maximum k l ik il).choose_spec.2
  posSum := sum_volume_pos k l ik il

end Dar.Bodies
