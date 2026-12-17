module

public import Dar.SectionPatch

@[expose] public section

/-!
# Disintegration over the parallel sections of a boundary patch

Multiplying the normal measure by its positive vertical component
gives the volume of a prism. Taking parallel sections commutes with
forming the prism. The resulting density in each section is again the
positive vertical component times the surface area measure.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor

variable {n j : ℕ} [NeZero n] [NeZero j] {F : Frame n j} {t : F.Vᗮ}
  {K Y : ConvexBody (E n)} {s : ℝ} {A : Set (U n)}

namespace Frame
omit [NeZero n] [NeZero j] in
private theorem inactive (ht : ¬F.Active K t) (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (he : ∀ u ∈ A, 0 < ⟪u.val,F.axis.val⟫) :
    F.slice t (patch K A) = ∅ ∧ F.represented K A t = ∅ := by
  constructor
  · apply eq_empty_of_forall_notMem
    rintro y ⟨u,hu,h⟩
    exact ht (active_of_bundle hs hk h (F.direction_pos (he u hu)).1)
  · apply eq_empty_of_forall_notMem
    rintro _ ⟨u,⟨hu,y,h⟩,rfl⟩
    exact ht (active_of_bundle hs hk h (F.direction_pos (he u hu)).1)

omit [NeZero n] in
theorem slice_prism_volume (F : Frame n j) (hj : 2 ≤ j) (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (ha : MeasurableSet A) (he : ∀ u ∈ A, 0 < ⟪u.val,F.axis.val⟫)
    (hd : InjOn F.direction A) (t : F.Vᗮ) :
    volume (F.slice t (prism F.axis (patch K A))) =
      mass (F.body K t) F.vertical (F.represented K A t) := by
  rw [prism_slice]
  by_cases ht : F.Active K t
  · rw [ht.patch_eq]
    exact (mass_eq_volume hj (ht.regular hs hk) ht.body_full
      (F.measurable_represented K t ha he hd) (F.represented_pos K t he)).symm
  obtain ⟨h₀,h₁⟩ := inactive ht hs hk he
  rw [h₀,h₁]
  simp [prism,mass]

theorem measurable_section_mass (F : Frame n j) (hj : 2 ≤ j)
    (hi : (interior (K : Set (E n))).Nonempty) (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (ha : MeasurableSet A) (he : ∀ u ∈ A, 0 < ⟪u.val,F.axis.val⟫)
    (hd : InjOn F.direction A) :
    Measurable fun t : F.Vᗮ => mass (F.body K t) F.vertical (F.represented K A t) := by
  have hr : Regular K := hk.symm ▸ regular_parallel Y hs
  have hm := (upper_patch K he).prism_measurable (hr.measurable_patch hi ha)
  let g := fun z : F.Vᗮ × E j => F.point z.1 z.2
  have hg : Measurable g := by unfold g point; fun_prop
  simp_rw [← F.slice_prism_volume hj hs hk ha he hd]
  exact measurable_measure_prodMk_left (hm.preimage hg)

theorem disintegrate (F : Frame n j) (hn : 2 ≤ n) (hj : 2 ≤ j)
    (hi : (interior (K : Set (E n))).Nonempty) (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (ha : MeasurableSet A) (he : ∀ u ∈ A, 0 < ⟪u.val,F.axis.val⟫)
    (hd : InjOn F.direction A) :
    mass K F.axis A = ∫⁻ t : F.Vᗮ, mass (F.body K t) F.vertical (F.represented K A t) := by
  have hr : Regular K := hk.symm ▸ regular_parallel Y hs
  have hm := (upper_patch K he).prism_measurable (hr.measurable_patch hi ha)
  rw [mass_eq_volume hn hr hi ha he,F.volume_slices hm]
  exact lintegral_congr (F.slice_prism_volume hj hs hk ha he hd)

theorem disintegrate_index (F : Frame n j) (hn : 2 ≤ n) (hj : 2 ≤ j)
    (hi : (interior (K : Set (E n))).Nonempty) (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (ha : MeasurableSet A) (he : ∀ u ∈ A, 0 < ⟪u.val,F.axis.val⟫)
    (hd : InjOn F.direction A) {D : Set F.Vᗮ} (hm : MeasurableSet D) :
    ENNReal.ofReal (∫ x in patch K A ∩ F.index ⁻¹' D,
      ⟪(normal K x).val,F.axis.val⟫ ∂surf K) =
      ∫⁻ t in D, mass (F.body K t) F.vertical (F.represented K A t) := by
  classical
  have hr : Regular K := hk.symm ▸ regular_parallel Y hs
  let S := patch K A ∩ F.index ⁻¹' D
  have hS : MeasurableSet S := (hr.measurable_patch hi ha).inter (hm.preimage F.index.continuous.measurable)
  have hu : Upper K F.axis S := fun _ hx => upper_patch K he hx.1
  have hne : volume (project F.axis '' S) ≠ ∞ :=
    ((measure_mono (Set.image_mono (hu.frontier.trans K.isClosed.frontier_subset))).trans_lt
      ((K.isCompact.image (project F.axis).continuous).measure_lt_top)).ne
  rw [← hu.projection hn hr hi hS,Measure.real_def,ENNReal.ofReal_toReal hne,
    ← hu.volume_prism hS,F.volume_slices (hu.prism_measurable hS),← lintegral_indicator hm]
  apply lintegral_congr
  intro t
  rw [prism_slice]
  by_cases h : t ∈ D
  · have heq : F.slice t S = F.slice t (patch K A) := by
      ext x
      simp [slice,S,h]
    rw [heq,indicator_of_mem h,← F.slice_prism_volume hj hs hk ha he hd,prism_slice]
  have heq : F.slice t S = ∅ := by
    ext x
    simp [slice,S,h]
  rw [heq,indicator_of_notMem h]
  simp [prism]

end Frame
end Dar.Boundary.Chart
