module

public import Dar.Competitor
import PaperLib.Geometry.Convex.Homothetic
import TauCeti.Analysis.Convex.Measure

@[expose] public section

/-!
# Caps of prescribed volume

The volume of a cap is jointly continuous in the direction and the
height of the cutting plane. Each proper positive fraction determines
a unique height. At that height the cap itself varies continuously in
the Hausdorff metric.
-/

open Metric Filter MeasureTheory Set ConvexBody Topology
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar
open Competitor

variable {n : ℕ}

/-- The closed cap in the direction of the unit vector u. -/
def capSet (C : ConvexBody (E n)) (u : U n) (s : ℝ) : Set (E n) :=
  {x ∈ (C : Set (E n)) | s ≤ ⟪x, u.val⟫}

theorem isCompact_capSet (C : ConvexBody (E n)) (u : U n) (s : ℝ) :
    IsCompact (capSet C u s) :=
  C.isCompact.inter_right (isClosed_le (continuous_const (y := s))
    (show Continuous (fun x : E n => ⟪x, u.val⟫) by fun_prop))

theorem convex_capSet (C : ConvexBody (E n)) (u : U n) (s : ℝ) :
    Convex ℝ (capSet C u s) :=
  C.convex.inter (convex_halfSpace_ge (f := fun x => ⟪x, u.val⟫)
    ⟨fun _ _ => inner_add_left _ _ _, fun _ _ => real_inner_smul_left _ _ _⟩ s)

theorem capSet_antitone (C : ConvexBody (E n)) (u : U n) : Antitone (capSet C u) :=
  fun _ _ hst _ hx => ⟨hx.1, hst.trans hx.2⟩

theorem capVolume_antitone (C : ConvexBody (E n)) (u : U n) :
    Antitone (fun s => volume.real (capSet C u s)) :=
  fun _ _ hst => measureReal_mono (capSet_antitone C u hst)
    (isCompact_capSet C u _).measure_lt_top.ne

/-- A plane orthogonal to a unit vector is a translate of a proper subspace. -/
theorem null_cap_plane (u : U n) (s : ℝ) :
    volume {x : E n | ⟪x, u.val⟫ = s} = 0 := by
  let f : E n →ₗ[ℝ] ℝ := (innerₗ (E n)).flip u.val
  have hu : f u.val = 1 := by
    change ⟪u.val, u.val⟫ = 1
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.property, one_pow]
  have hk : LinearMap.ker f ≠ ⊤ := by
    intro hk
    have hz := LinearMap.mem_ker.mp (show u.val ∈ LinearMap.ker f by rw [hk]; trivial)
    exact one_ne_zero (hu.symm.trans hz)
  have hsub : {x : E n | ⟪x, u.val⟫ = s} ⊆ s • u.val +ᵥ (LinearMap.ker f : Set (E n)) := by
    intro x hx
    refine ⟨x - s • u.val, ?_, by simp [vadd_eq_add]⟩
    change f (x - s • u.val) = 0
    rw [map_sub, map_smul, hu, show f x = s from hx, smul_eq_mul, mul_one, sub_self]
  refine measure_mono_null hsub ?_
  rw [measure_vadd]
  exact Measure.addHaar_submodule volume _ hk

theorem continuous_capVolume (C : ConvexBody (E n)) :
    Continuous (fun z : U n × ℝ => volume.real (capSet C z.1 z.2)) := by
  let F (z : U n × ℝ) := (capSet C z.1 z.2).indicator (1 : E n → ℝ)
  have he (z : U n × ℝ) : volume.real (capSet C z.1 z.2) = ∫ x, F z x :=
    (integral_indicator_one (isCompact_capSet C _ _).measurableSet).symm
  have hi : Integrable ((C : Set (E n)).indicator (1 : E n → ℝ)) volume :=
    (integrable_indicator_iff C.isCompact.measurableSet).mpr
      (integrableOn_const C.isCompact.measure_lt_top.ne)
  simp_rw [he]
  rw [continuous_iff_continuousAt]
  intro z
  refine continuousAt_of_dominated ?_ ?_ hi ?_
  · exact Eventually.of_forall fun w => (measurable_one.indicator
      (isCompact_capSet C w.1 w.2).measurableSet).aestronglyMeasurable
  · refine Eventually.of_forall fun w => Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ capSet C w.1 w.2
    · simp [F, hx, hx.1]
    · by_cases hc : x ∈ C <;> simp [F, hx, hc]
  · have hne : ∀ᵐ x : E n ∂volume, ⟪x, z.1.val⟫ ≠ z.2 := by
      rw [ae_iff]
      simp only [not_not]
      exact null_cap_plane z.1 z.2
    filter_upwards [hne] with x hx
    have hfi : ContinuousAt (fun w : U n × ℝ => ⟪x, w.1.val⟫) z := by fun_prop
    refine ContinuousAt.congr (continuousAt_const (y := F z x)) ?_
    rcases hx.lt_or_gt with h | h
    · filter_upwards [hfi.eventually_lt continuousAt_snd h] with w hw
      simp [F, capSet, not_le.mpr h, not_le.mpr hw]
    · filter_upwards [continuousAt_snd.eventually_lt hfi h] with w hw
      by_cases hc : x ∈ C <;> simp [F, capSet, h.le, hw.le, hc]


variable {C : ConvexBody (E n)}
variable (hC : (interior (C : Set (E n))).Nonempty) (u : U n) (p : Ioo (0 : ℝ) 1)
include hC

private theorem fraction_bounds :
    0 < p.val * volume.real (C : Set (E n)) ∧
      p.val * volume.real (C : Set (E n)) < volume.real (C : Set (E n)) := by
  have hv : 0 < volume.real (C : Set (E n)) :=
    ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume hC).ne'
      C.isCompact.measure_lt_top.ne
  exact ⟨mul_pos p.property.1 hv, mul_lt_of_lt_one_left hv p.property.2⟩

theorem cap_interior {s : ℝ}
    (hs : volume.real (capSet C u s) = p.val * volume.real (C : Set (E n))) :
    (interior (capSet C u s)).Nonempty := by
  refine Set.nonempty_iff_ne_empty.mpr fun he => ?_
  have hz : volume (capSet C u s) = 0 :=
    (convex_capSet C u s).addHaar_eq_zero_iff_interior_eq_empty.mpr he
  have hpos := (fraction_bounds hC p).1
  rw [← hs, Measure.real, hz] at hpos
  simp at hpos

private theorem cap_level_unique {s t : ℝ}
    (hs : volume.real (capSet C u s) = p.val * volume.real (C : Set (E n)))
    (ht : volume.real (capSet C u t) = p.val * volume.real (C : Set (E n))) :
    t ≤ s := by
  by_contra! hst
  have hes := PaperLib.Convex.eq_of_subset_of_volume_real_le
    (isCompact_capSet C u t).isClosed (convex_capSet C u s) (cap_interior hC u p ht)
    (capSet_antitone C u hst.le) (isCompact_capSet C u s).isBounded (hs.trans ht.symm).le
  have hex : ∃ x ∈ C, ⟪x, u.val⟫ < s := by
    by_contra! he
    have hf : capSet C u s = (C : Set (E n)) :=
      Set.Subset.antisymm (fun _ h => h.1) fun x hx => ⟨hx, he x hx⟩
    rw [hf] at hs
    exact (fraction_bounds hC p).2.ne hs.symm
  obtain ⟨x,hx,hxl⟩ := hex
  obtain ⟨y,hy⟩ := (cap_interior hC u p ht).mono interior_subset
  have hf : Continuous (fun z : E n => ⟪z, u.val⟫) := by fun_prop
  obtain ⟨z,hz,he⟩ := C.convex.isPreconnected.intermediate_value hx hy.1 hf.continuousOn
    (show s ∈ Icc ⟪x, u.val⟫ ⟪y, u.val⟫ from ⟨hxl.le, hst.le.trans hy.2⟩)
  have hz' := hes.symm.subset (show z ∈ capSet C u s from ⟨hz, he.ge⟩)
  exact hst.not_ge (hz'.2.trans he.le)

/-- Each proper positive fraction of the volume fixes the height uniquely. -/
theorem existsUnique_capHeight :
    ∃! s : ℝ, volume.real (capSet C u s) = p.val * volume.real (C : Set (E n)) := by
  let f (x : E n) := ⟪x, u.val⟫
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨a, _, ha⟩ := C.isCompact.exists_isMinOn C.nonempty hf.continuousOn
  obtain ⟨b, hb, hb'⟩ := C.isCompact.exists_isMaxOn C.nonempty hf.continuousOn
  have hl : capSet C u (f a) = (C : Set (E n)) :=
    Set.Subset.antisymm (fun _ h => h.1) fun _ hx => ⟨hx, ha hx⟩
  have hr : capSet C u (f b + 1) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    exact (lt_add_one (f b)).not_ge (hx.2.trans (hb' hx.1))
  have hvol : Continuous (fun t => volume.real (capSet C u t)) :=
    (continuous_capVolume C).comp (continuous_const.prodMk continuous_id)
  have hab : f a ≤ f b + 1 := (ha hb).trans (lt_add_one _).le
  have hmem : p.val * volume.real (C : Set (E n)) ∈
      Icc (volume.real (capSet C u (f b + 1))) (volume.real (capSet C u (f a))) := by
    rw [hl, hr, measureReal_empty]
    exact ⟨(fraction_bounds hC p).1.le, (fraction_bounds hC p).2.le⟩
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc' hab hvol.continuousOn hmem
  exact ⟨s, hs, fun t ht => le_antisymm (cap_level_unique hC u p hs ht)
    (cap_level_unique hC u p ht hs)⟩


/-- Height of the supporting cut whose upper cap has relative volume p. -/
noncomputable def capHeight : ℝ := (existsUnique_capHeight hC u p).exists.choose

theorem volume_capSet_capHeight :
    volume.real (capSet C u (capHeight hC u p)) = p.val * volume.real (C : Set (E n)) :=
  (existsUnique_capHeight hC u p).exists.choose_spec

theorem capHeight_eq {s : ℝ}
    (hs : volume.real (capSet C u s) = p.val * volume.real (C : Set (E n))) :
    capHeight hC u p = s :=
  (existsUnique_capHeight hC u p).unique (volume_capSet_capHeight hC u p) hs

theorem lt_capHeight_iff {s : ℝ} :
    s < capHeight hC u p ↔ p.val * volume.real (C : Set (E n)) < volume.real (capSet C u s) := by
  have ha := capVolume_antitone C u
  have he := volume_capSet_capHeight hC u p
  constructor
  · intro hs
    exact lt_of_le_of_ne (he.ge.trans (ha hs.le)) fun hh => hs.ne' (capHeight_eq hC u p hh.symm)
  · intro hs
    exact lt_of_not_ge fun hl => hs.not_ge ((ha hl).trans he.le)

theorem capHeight_lt_iff {s : ℝ} :
    capHeight hC u p < s ↔ volume.real (capSet C u s) < p.val * volume.real (C : Set (E n)) := by
  have ha := capVolume_antitone C u
  have he := volume_capSet_capHeight hC u p
  constructor
  · intro hs
    exact lt_of_le_of_ne ((ha hs.le).trans he.le) fun hh => hs.ne (capHeight_eq hC u p hh)
  · intro hs
    exact lt_of_not_ge fun hl => hs.not_ge (he.ge.trans (ha hl))

theorem capHeight_bounds :
    -h C (-u) < capHeight hC u p ∧ capHeight hC u p < h C u := by
  have ha : capSet C u (-h C (-u)) = (C : Set (E n)) := by
    refine Set.Subset.antisymm (fun _ hx => hx.1) fun x hx => ⟨hx, ?_⟩
    have hl := inner_le_innerSupportFun (-u.val) hx
    rw [inner_neg_right] at hl
    exact neg_le.mp hl
  have hb : volume (capSet C u (h C u)) = 0 :=
    measure_mono_null (fun _ hx => le_antisymm (inner_le_innerSupportFun u.val hx.1) hx.2)
      (null_cap_plane u (h C u))
  rw [lt_capHeight_iff, capHeight_lt_iff, ha, show volume.real (capSet C u (h C u)) = 0 by
    simp [Measure.real, hb]]
  exact (fraction_bounds hC p).symm

omit hC in
theorem volume_capSet_add_neg (C : ConvexBody (E n)) (u : U n) (s : ℝ) :
    volume.real (capSet C u s) + volume.real (capSet C (-u) (-s)) =
      volume.real (C : Set (E n)) := by
  have hn : capSet C (-u) (-s) = {x ∈ (C : Set (E n)) | ⟪x,u.val⟫ ≤ s} := by
    ext x
    simp [capSet, show (-u).val = -u.val from rfl, inner_neg_right]
  have hu : capSet C u s ∪ capSet C (-u) (-s) = (C : Set (E n)) := by
    rw [hn]
    ext x
    exact ⟨fun h => h.elim And.left And.left, fun hx =>
      (le_total s ⟪x,u.val⟫).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)⟩
  have hi : volume (capSet C u s ∩ capSet C (-u) (-s)) = 0 := by
    rw [hn]
    exact measure_mono_null (fun _ hx => le_antisymm hx.2.2 hx.1.2) (null_cap_plane u s)
  have hv := measureReal_union_add_inter (μ := volume)
    (isCompact_capSet C (-u) (-s)).measurableSet (isCompact_capSet C u s).measure_lt_top.ne
    (isCompact_capSet C (-u) (-s)).measure_lt_top.ne
  rw [hu, show volume.real (capSet C u s ∩ capSet C (-u) (-s)) = 0 by
    simp [Measure.real, hi], add_zero] at hv
  exact hv.symm

theorem capHeight_neg :
    capHeight hC (-u) ⟨1 - p.val, Set.Ioo.one_sub_mem p.property⟩ = -capHeight hC u p := by
  apply capHeight_eq
  have hvol := volume_capSet_add_neg C u (capHeight hC u p)
  rw [volume_capSet_capHeight] at hvol
  dsimp only
  linarith

theorem continuous_capHeight :
    Continuous (fun z : U n × Ioo (0 : ℝ) 1 => capHeight hC z.1 z.2) := by
  have hm : Continuous (fun z : U n × Ioo (0 : ℝ) 1 =>
      z.2.val * volume.real (C : Set (E n))) := by fun_prop
  have hv (s : ℝ) : Continuous (fun z : U n × Ioo (0 : ℝ) 1 => volume.real (capSet C z.1 s)) :=
    (continuous_capVolume C).comp (continuous_fst.prodMk continuous_const)
  apply continuous_iff_continuousAt.mpr
  intro z
  refine tendsto_order.mpr ⟨fun s hs => ?_, fun s hs => ?_⟩
  · have hc := (lt_capHeight_iff hC z.1 z.2).mp hs
    filter_upwards [hm.continuousAt.eventually_lt (hv s).continuousAt hc] with w hw
    exact (lt_capHeight_iff hC w.1 w.2).mpr hw
  · have hc := (capHeight_lt_iff hC z.1 z.2).mp hs
    filter_upwards [(hv s).continuousAt.eventually_lt hm.continuousAt hc] with w hw
    exact (capHeight_lt_iff hC w.1 w.2).mpr hw

/-- The upper cap as a convex body, without translating its center. -/
noncomputable def capBody : ConvexBody (E n) :=
  ⟨capSet C u (capHeight hC u p), convex_capSet _ _ _, isCompact_capSet _ _ _,
    (cap_interior hC u p (volume_capSet_capHeight hC u p)).mono interior_subset⟩

theorem coe_capBody :
    (capBody hC u p : Set (E n)) = capSet C u (capHeight hC u p) := rfl

theorem volume_capBody :
    volume.real (capBody hC u p : Set (E n)) = p.val * volume.real (C : Set (E n)) :=
  volume_capSet_capHeight hC u p

theorem interior_capBody :
    (interior (capBody hC u p : Set (E n))).Nonempty :=
  cap_interior hC u p (volume_capSet_capHeight hC u p)


/-- A point on the cutting plane can be approximated inside the same
cap by points strictly above the plane. -/
private theorem exists_near_strict {x : E n} (hx : x ∈ capBody hC u p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ C, dist x y < ε ∧ capHeight hC u p < ⟪y, u.val⟫ := by
  obtain ⟨a, ha, hsa⟩ := C.exists_mem_inner_eq_innerSupportFun u.val
  have ha' : capHeight hC u p < ⟪a, u.val⟫ := hsa.symm ▸ (capHeight_bounds hC u p).2
  let f (t : ℝ) := (1 - t) • x + t • a
  have hf : ContinuousAt (fun t => dist x (f t)) 0 := by unfold f; fun_prop
  have hn := hf.eventually_lt (continuousAt_const (y := ε)) (by simpa [f] using hε)
  obtain ⟨t, ht, hlt, hd⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
    (((show ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 from gt_mem_nhds zero_lt_one).and hn).filter_mono
      nhdsWithin_le_nhds)).exists
  have hx' : x ∈ capSet C u (capHeight hC u p) := hx
  have ht' := sub_nonneg.mpr hlt.le
  refine ⟨f t, C.convex hx'.1 ha ht' ht.le (sub_add_cancel _ _), hd, ?_⟩
  unfold f
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left hx'.2 ht', mul_lt_mul_of_pos_left ha' ht]

/-- Near a fixed cutting plane every point of either cap lies close to
one common to both. Compactness makes this estimate uniform in the point. -/
theorem continuous_capBody :
    Continuous (fun z : U n × Ioo (0 : ℝ) 1 => capBody hC z.1 z.2) := by
  let B (z : U n × Ioo (0 : ℝ) 1) := capBody hC z.1 z.2
  let s (z : U n × Ioo (0 : ℝ) 1) := capHeight hC z.1 z.2
  have hs : Continuous s := continuous_capHeight hC
  apply continuous_iff_continuousAt.mpr
  intro z
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' := half_pos hε
  have local_approx : ∀ᶠ w in 𝓝 z, ∀ x ∈ (C : Set (E n)),
      x ∈ B z ∨ x ∈ B w → ∃ y ∈ B z, y ∈ B w ∧ dist x y ≤ ε / 2 := by
    apply C.isCompact.eventually_forall_of_forall_eventually
    intro x hx
    by_cases hx' : x ∈ B z
    · obtain ⟨y, hy, hd, hy'⟩ := exists_near_strict hC z.1 z.2 hx' hε'
      have h1 : Continuous (fun t : (U n × Ioo (0 : ℝ) 1) × E n => dist t.2 y) := by fun_prop
      have h2 : Continuous (fun t : (U n × Ioo (0 : ℝ) 1) × E n => ⟪y, t.1.1.val⟫) := by fun_prop
      have h3 : Continuous (fun t : (U n × Ioo (0 : ℝ) 1) × E n => s t.1) := hs.comp continuous_fst
      filter_upwards [h1.continuousAt.eventually_lt continuousAt_const hd,
        h3.continuousAt.eventually_lt h2.continuousAt hy'] with t ht ht'
      exact fun _ => ⟨y, ⟨hy, hy'.le⟩, ⟨hy, ht'.le⟩, ht.le⟩
    · have hl : ⟪x, z.1.val⟫ < s z := lt_of_not_ge fun h => hx' ⟨hx, h⟩
      have h1 : Continuous (fun t : (U n × Ioo (0 : ℝ) 1) × E n => ⟪t.2, z.1.val⟫) := by fun_prop
      have h2 : Continuous (fun t : (U n × Ioo (0 : ℝ) 1) × E n => ⟪t.2, t.1.1.val⟫) := by fun_prop
      have h3 : Continuous (fun t : (U n × Ioo (0 : ℝ) 1) × E n => s t.1) := hs.comp continuous_fst
      filter_upwards [h1.continuousAt.eventually_lt continuousAt_const hl,
        h2.continuousAt.eventually_lt h3.continuousAt hl] with t ht ht'
      exact fun h => (h.elim (fun h => ht.not_ge h.2) (fun h => ht'.not_ge h.2)).elim
  filter_upwards [local_approx] with w hw
  change dist (B w) (B z) < ε
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply hausdorffDist_le_of_mem_dist hε'.le
  · intro x hx
    obtain ⟨y, hy, _, hd⟩ := hw x hx.1 (Or.inr hx)
    exact ⟨y, hy, hd⟩
  · intro x hx
    obtain ⟨y, _, hy, hd⟩ := hw x hx.1 (Or.inl hx)
    exact ⟨y, hy, hd⟩

end Dar
