module

public import Dar.Slabs
public import Mathlib.Analysis.Convex.Measure

@[expose] public section

/-!
# Continuity of the overlap of horizontal sections

At a height meeting the interior of a convex body, the section of the
body lies in the closure of the section of its interior. The frontier
of the latter section is null. Thus almost every point is either inside
the body or outside it throughout a neighborhood of the height in
question. Dominated convergence applies for each fixed translation.
-/

open MeasureTheory Set Filter
open scoped Pointwise Topology

namespace Dar

variable {j : ℕ} {X Y : Set (ℝ × Space j)}

private theorem horizontal_combo {a b : ℝ} (hab : a + b = 1) (t : ℝ) (x y : Space j) :
    a • (t, x) + b • (t, y) = (t, a • x + b • y) := by
  rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hab, one_smul]

/-- Off a null set, membership in a section is locally constant in the height. -/
private theorem ae_stable_slice (hx : IsCompact X) (cx : Convex ℝ X)
    {t : ℝ} {u : Space j} (hu : (t, u) ∈ interior X) :
    ∀ᵐ y : Space j ∂volume, ∀ᶠ s in 𝓝 t, (s, y) ∈ X ↔ (t, y) ∈ X := by
  let U := Prod.mk t ⁻¹' interior X
  have hconv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    have h := cx.interior (show (t, x) ∈ interior X from hx)
      (show (t, y) ∈ interior X from hy) ha hb hab
    rw [horizontal_combo hab] at h
    exact h
  have hgood : ∀ᵐ y : Space j ∂volume, y ∉ frontier U := by
    rw [ae_iff]
    simp only [not_not, ofPred_mem_eq]
    exact hconv.addHaar_frontier volume
  filter_upwards [hgood] with y hy
  have hc : Continuous (fun s : ℝ => (s, y)) := continuous_id.prodMk continuous_const
  by_cases h : (t, y) ∈ X
  · have hseg : openSegment ℝ y u ⊆ U := by
      rintro _ ⟨a, b, ha, hb, hab, rfl⟩
      have hi := cx.combo_self_interior_mem_interior h hu ha.le hb hab
      rw [horizontal_combo hab] at hi
      exact hi
    have hcl : y ∈ closure U :=
      closure_mono hseg (segment_subset_closure_openSegment (left_mem_segment ℝ y u))
    have hi : y ∈ interior U := by
      by_contra hnot
      exact hy ⟨hcl, hnot⟩
    have hxy : (t, y) ∈ interior X := show y ∈ U from interior_subset hi
    have he : ∀ᶠ s in 𝓝 t, (s, y) ∈ X :=
      hc.continuousAt (mem_interior_iff_mem_nhds.mp hxy)
    exact he.mono fun s hs => iff_of_true hs h
  · have he : ∀ᶠ s in 𝓝 t, (s, y) ∉ X :=
      hc.continuousAt (hx.isClosed.isOpen_compl.mem_nhds h)
    exact he.mono fun s hs => iff_of_false hs h

/-- Continuity for each fixed horizontal translation on an open interval
of heights whose sections meet the interiors of both bodies. -/
theorem sectionArea_continuousOn (hx : IsCompact X) (hy : IsCompact Y)
    (cx : Convex ℝ X) (cy : Convex ℝ Y) {l r : ℝ}
    (hi : ∀ t ∈ Ioo l r, ∃ y, (t, y) ∈ interior X ∧ (t, y) ∈ interior Y)
    (z : Space j) : ContinuousOn (fun t => sectionArea X Y t z) (Ioo l r) := by
  let S := fun s : ℝ => (Prod.mk s ⁻¹' X) ∩ shift z (Prod.mk s ⁻¹' Y)
  let F := fun s => (S s).indicator (1 : Space j → ℝ)
  have hs (s : ℝ) : MeasurableSet (S s) := by
    unfold S
    rw [shift, image_add_left]
    exact (hx.measurableSet.preimage (measurable_const.prodMk measurable_id)).inter
      ((hy.measurableSet.preimage (measurable_const.prodMk measurable_id)).preimage
        (measurable_const_add _))
  have hrepr : (fun t => sectionArea X Y t z) = (fun t => ∫ y, F t y) := by
    funext t
    exact (integral_indicator_one (hs t)).symm
  let D := Prod.snd '' X
  have hD : IsCompact D := hx.image continuous_snd
  have hb : Integrable (D.indicator (1 : Space j → ℝ)) volume :=
    (integrable_indicator_iff hD.measurableSet).mpr (integrableOn_const hD.measure_lt_top.ne)
  rw [hrepr]
  intro t ht
  obtain ⟨u, huX, huY⟩ := hi t ht
  apply ContinuousAt.continuousWithinAt
  refine continuousAt_of_dominated ?_ ?_ hb ?_
  · exact Eventually.of_forall fun s =>
      (measurable_one.indicator (hs s)).aestronglyMeasurable
  · refine Eventually.of_forall fun s => Eventually.of_forall fun y => ?_
    have hsub : S s ⊆ D := fun w hw => ⟨(s, w), hw.1, rfl⟩
    by_cases hs : y ∈ S s
    · simp [F, hs, hsub hs]
    · by_cases hd : y ∈ D <;> simp [F, hs, hd]
  · have hv := (measurePreserving_add_left volume (-z)).quasiMeasurePreserving.ae
      (ae_stable_slice hy cy huY)
    filter_upwards [ae_stable_slice hx cx huX, hv] with y hX hY
    refine (continuousAt_const (y := F t y)).congr ?_
    filter_upwards [hX, hY] with s hsX hsY
    have he : y ∈ S s ↔ y ∈ S t := by
      simp only [S, shift, image_add_left, mem_inter_iff, mem_preimage]
      exact and_congr hsX hsY
    by_cases h : y ∈ S t
    · exact (indicator_of_mem h _).trans (indicator_of_mem (he.mpr h) _).symm
    · exact (indicator_of_notMem h _).trans (indicator_of_notMem (mt he.mp h) _).symm

end Dar
