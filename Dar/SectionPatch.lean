module

public import Dar.SectionRegular

@[expose] public section

/-!
# Upper patches and their projected normal sets

An upper patch is indexed by a Borel set of normals in an open
hemisphere. Each parallel section sees the projected normals for
which the corresponding exposed face reaches the section.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor

variable {n j : ℕ} {K : ConvexBody (E n)} {e : U n} {x : E n} {A : Set (U n)}

def patch (K : ConvexBody (E n)) (A : Set (U n)) : Set (E n) :=
  {x | ∃ u ∈ A, (u,x) ∈ bundle K}

noncomputable def mass (K : ConvexBody (E n)) (e : U n) (A : Set (U n)) : ℝ≥0∞ :=
  ENNReal.ofReal (∫ u in A, ⟪u.val,e.val⟫ ∂areaMeasure (n-1) K)

theorem upper_patch (K : ConvexBody (E n)) (h : ∀ u ∈ A, 0 < ⟪u.val,e.val⟫) :
    Upper K e (patch K A) := by
  rintro _ ⟨u,hu,hx⟩
  exact ⟨u,hx,h u hu⟩

theorem patch_subset : patch K A ⊆ frontier (K : Set (E n)) := by
  rintro _ ⟨_,_,hx⟩
  exact (mem_bundle_iff.mp hx).mem_frontier

variable [NeZero n]

theorem Regular.patch_eq (hr : Regular K) (hi : (interior (K : Set (E n))).Nonempty)
    (A : Set (U n)) : patch K A = frontier (K : Set (E n)) ∩ normal K ⁻¹' A := by
  ext x
  constructor
  · rintro ⟨u,hu,hx⟩
    exact ⟨(mem_bundle_iff.mp hx).mem_frontier,show normal K x ∈ A by rw [hr.normal_eq hi hx]; exact hu⟩
  · rintro ⟨hx,hu⟩
    exact ⟨_,hu,mem_bundle_iff.mpr (normal_spec hi hx)⟩

theorem Regular.measurable_patch (hr : Regular K) (hi : (interior (K : Set (E n))).Nonempty)
    (ha : MeasurableSet A) : MeasurableSet (patch K A) := by
  rw [hr.patch_eq hi,← Subtype.image_preimage_coe]
  exact isClosed_frontier.measurableSet.subtype_image
    (ha.preimage (hr.continuous_normal hi).domRestrict.measurable)

theorem mass_eq_volume (hn : 2 ≤ n) (hr : Regular K) (hi : (interior (K : Set (E n))).Nonempty)
    (ha : MeasurableSet A) (he : ∀ u ∈ A, 0 < ⟪u.val,e.val⟫) :
    mass K e A = volume (prism e (patch K A)) := by
  have h := upper_patch K he
  have hm := hr.measurable_patch hi ha
  have hne : volume (project e '' patch K A) ≠ ∞ :=
    ((measure_mono (Set.image_mono (patch_subset.trans K.isClosed.frontier_subset))).trans_lt
      ((K.isCompact.image (project e).continuous).measure_lt_top)).ne
  have hu : Measurable (A.indicator (fun u : U n => ⟪u.val,e.val⟫)) :=
    (show Continuous (fun u : U n => ⟪u.val,e.val⟫) by fun_prop).measurable.indicator ha
  rw [mass,h.volume_prism hm,← ENNReal.ofReal_toReal hne,← Measure.real_def,
    h.projection hn hr hi hm,← area_map hn hi,← integral_indicator ha,
    integral_map (ae_normal hn hi) hu.aestronglyMeasurable,← integral_indicator hm]
  apply congrArg ENNReal.ofReal
  apply integral_congr_ae
  filter_upwards [ae_frontier K] with x hx
  by_cases hu' : normal K x ∈ A <;> simp [hr.patch_eq hi,hx,hu']

namespace Frame
variable {F : Frame n j} {t : F.Vᗮ} {u : U n}

def reaches (F : Frame n j) (K : ConvexBody (E n)) (t : F.Vᗮ) : Set (U n) :=
  {u | ∃ y, (u,F.point t y) ∈ bundle K}

noncomputable def represented (F : Frame n j) (K : ConvexBody (E n)) (A : Set (U n)) (t : F.Vᗮ) :
    Set (U j) := F.direction '' (A ∩ F.reaches K t)

omit [NeZero n] in
theorem reaches_iff : u ∈ F.reaches K t ↔ ∃ x, (u,x) ∈ bundle K ∧ F.index x = t := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨_,hy,F.index_point _ _⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨F.part x,by rw [point_index]; exact hx⟩

omit [NeZero n] in
theorem closed_reaches (F : Frame n j) (K : ConvexBody (E n)) (t : F.Vᗮ) :
    IsClosed (F.reaches K t) := by
  let D := bundle K ∩ {p : U n × E n | F.index p.2 = t}
  have hc : IsCompact (bundle K) := (isCompact_univ.prod K.isCompact).of_isClosed_subset
    (bundle_closed K) (fun _ hx => ⟨mem_univ _,hx.1⟩)
  have hd : IsCompact D := hc.inter_right (isClosed_eq (F.index.continuous.comp continuous_snd)
    continuous_const)
  have he : F.reaches K t = Prod.fst '' D := by
    ext u
    rw [reaches_iff]
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨(u,x),⟨hx,h⟩,rfl⟩
    · rintro ⟨⟨u,x⟩,⟨hx,h⟩,rfl⟩
      exact ⟨x,hx,h⟩
  rw [he]
  exact (hd.image continuous_fst).isClosed

omit [NeZero n] in
theorem measurable_represented (F : Frame n j) (K : ConvexBody (E n)) (t : F.Vᗮ)
    (ha : MeasurableSet A) (he : ∀ u ∈ A, 0 < ⟪u.val,F.axis.val⟫)
    (hd : InjOn F.direction A) : MeasurableSet (F.represented K A t) :=
  (ha.inter (F.closed_reaches K t).measurableSet).image_of_continuousOn_injOn
    (F.continuousOn_direction.mono fun u hu => (F.direction_pos (he u hu.1)).1)
    (hd.mono inter_subset_left)

omit [NeZero n] in
theorem represented_pos (F : Frame n j) (K : ConvexBody (E n)) (t : F.Vᗮ)
    (he : ∀ u ∈ A, 0 < ⟪u.val,F.axis.val⟫) :
    ∀ v ∈ F.represented K A t, 0 < ⟪v.val,F.vertical.val⟫ := by
  rintro _ ⟨u,hu,rfl⟩
  exact (F.direction_pos (he u hu.1)).2

omit [NeZero n] in
theorem Active.patch_eq (h : F.Active K t) (A : Set (U n)) :
    F.slice t (patch K A) = patch (F.body K t) (F.represented K A t) := by
  ext y
  constructor
  · rintro ⟨u,hu,hx⟩
    exact ⟨_,⟨u,⟨hu,⟨y,hx⟩⟩,rfl⟩,h.bundle hx⟩
  · rintro ⟨_,⟨u,⟨ha,z,hz⟩,rfl⟩,hy⟩
    have hm := h.mem.mp hy.1
    have ez : ⟪z,(F.direction u).val⟫ = Competitor.h (F.body K t) (F.direction u) := (h.bundle hz).2
    have ey : ⟪y,(F.direction u).val⟫ = Competitor.h (F.body K t) (F.direction u) := hy.2
    have eq : ⟪u.val,F.point t y⟫ = ⟪u.val,F.point t z⟫ := by
      rw [inner_point,inner_point,← F.recover u,real_inner_smul_left,real_inner_smul_left,
        real_inner_comm y,real_inner_comm z,ey,ez]
    refine ⟨u,ha,hm,?_⟩
    change ⟪F.point t y,u.val⟫ = Competitor.h K u
    rw [real_inner_comm,eq,real_inner_comm]
    exact hz.2

end Frame
end Dar.Boundary.Chart
