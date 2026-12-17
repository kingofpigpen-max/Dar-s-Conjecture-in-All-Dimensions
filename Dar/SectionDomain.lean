module

public import Dar.SectionAddition

@[expose] public section

/-!
# Borel domains of section charts

Admissibility means that the parameter lies in the interior of the
projected face. The projection condition and admissibility are Borel
in the direction and the parameter simultaneously.
-/

open TopologicalSpace Metric Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary.Chart.Frame
open Competitor

variable {n j : ℕ} (F : Frame n j) (K : ConvexBody (E n)) (u : U n)

noncomputable def foot (u : U n) := F.index '' exposed K u

theorem foot_mem (t : F.Vᗮ) : t ∈ F.foot K u ↔ u ∈ F.reaches K t := by
  rw [reaches_iff]
  rfl

theorem compact_foot : IsCompact (F.foot K u) := by
  have hk : IsCompact (exposed K u) := K.isCompact.of_isClosed_subset
    ((bundle_closed K).preimage (continuous_const.prodMk continuous_id)) (fun _ hx => hx.1)
  exact hk.image F.index.continuous

theorem convex_foot : Convex ℝ (F.foot K u) :=
  (Face.convex_exposed K u).linear_image F.index.toLinearMap

theorem measurable_interior :
    MeasurableSet {p : U n × F.Vᗮ | p.2 ∈ interior (F.foot K p.1)} := by
  let d := denseSeq F.Vᗮ
  let r := fun i : ℕ => 1 / ((i:ℝ)+1)
  have he : {p : U n × F.Vᗮ | p.2 ∈ interior (F.foot K p.1)} =
      ⋃ (i : ℕ), ⋂ (k : ℕ), {p | d k ∈ ball p.2 (r i)}ᶜ ∪
        Prod.fst ⁻¹' (F.reaches K (d k)) := by
    ext ⟨u,t⟩
    simp only [mem_ofPred_eq,mem_iUnion,mem_iInter,mem_union,mem_compl_iff,mem_preimage]
    rw [mem_interior_iff_mem_nhds,Metric.mem_nhds_iff]
    constructor
    · rintro ⟨ε,hε,h⟩
      obtain ⟨i,hi⟩ := exists_nat_one_div_lt hε
      refine ⟨i,fun k => or_iff_not_imp_left.mpr fun hk => ?_⟩
      exact (F.foot_mem K u _).mp (h (ball_subset_ball hi.le (not_not.mp hk)))
    · rintro ⟨i,hi⟩
      refine ⟨r i,by unfold r; positivity,?_⟩
      intro z hz
      by_contra hn
      obtain ⟨k,hk,hk'⟩ := (denseRange_denseSeq _).exists_mem_open
        (isOpen_ball.inter (F.compact_foot K u).isClosed.isOpen_compl) ⟨z,hz,hn⟩
      exact hk' ((F.foot_mem K u _).mpr ((hi k).resolve_left (not_not.mpr hk)))
  rw [he]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iInter fun k => MeasurableSet.union ?_
    ((F.closed_reaches K _).measurableSet.preimage measurable_fst)
  exact (isOpen_lt (continuous_const.dist continuous_snd) continuous_const).measurableSet.compl

theorem measurable_inj :
    MeasurableSet {u : U n | InjOn F.index (exposed K u)} := by
  let r := fun i : ℕ => 1 / ((i:ℝ)+1)
  let D := fun i => {p : U n × E n × E n |
    (p.1,p.2.1) ∈ bundle K ∧ (p.1,p.2.2) ∈ bundle K ∧
      F.index p.2.1 = F.index p.2.2 ∧ r i ≤ dist p.2.1 p.2.2}
  have hc (i) : IsCompact (D i) := by
    apply (isCompact_univ.prod (K.isCompact.prod K.isCompact)).of_isClosed_subset
    · exact ((bundle_closed K).preimage (by fun_prop :
        Continuous fun p : U n × E n × E n => (p.1,p.2.1))).inter
        (((bundle_closed K).preimage (by fun_prop :
          Continuous fun p : U n × E n × E n => (p.1,p.2.2))).inter
          ((isClosed_eq (by fun_prop : Continuous fun p : U n × E n × E n => F.index p.2.1)
            (by fun_prop : Continuous fun p : U n × E n × E n => F.index p.2.2)).inter
            (isClosed_le (continuous_const (y := r i)) (by fun_prop :
              Continuous fun p : U n × E n × E n => dist p.2.1 p.2.2))))
    · exact fun _ h => ⟨mem_univ _,h.1.1,h.2.1.1⟩
  have he : {u : U n | InjOn F.index (exposed K u)} = (⋃ i, Prod.fst '' D i)ᶜ := by
    ext u
    constructor
    · intro h h'
      obtain ⟨i,⟨u,x,y⟩,⟨hx,hy,he,hz⟩,rfl⟩ := mem_iUnion.mp h'
      have hpos : 0 < r i := by unfold r; positivity
      exact (dist_pos.mp (hpos.trans_le hz)) (h hx hy he)
    · intro h x hx y hy he
      by_contra hn
      obtain ⟨i,hi⟩ := exists_nat_one_div_lt (dist_pos.mpr hn)
      exact h (mem_iUnion.mpr ⟨i,(u,x,y),⟨hx,hy,he,hi.le⟩,rfl⟩)
  rw [he]
  exact (MeasurableSet.iUnion fun i => ((hc i).image continuous_fst).measurableSet).compl

noncomputable def region (t : F.Vᗮ) : Set (U n) :=
  {u | 0 < ⟪u.val,F.axis.val⟫ ∧ InjOn F.index (exposed K u) ∧ t ∈ interior (F.foot K u)}

theorem measurable_region (t : F.Vᗮ) : MeasurableSet (F.region K t) :=
  (isOpen_lt (continuous_const (y := (0:ℝ))) (by fun_prop :
    Continuous fun u : U n => ⟪u.val,F.axis.val⟫)).measurableSet.inter
    ((F.measurable_inj K).inter ((F.measurable_interior K).preimage
      (measurable_id.prodMk (measurable_const (a := t)))))

variable {K F u} {t : F.Vᗮ}

theorem reaches_region (h : u ∈ F.region K t) : u ∈ F.reaches K t :=
  (F.foot_mem K u _).mp (interior_subset h.2.2)

theorem region_inj {Y : ConvexBody (E n)} {s : ℝ} (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (F : Frame n j) (t : F.Vᗮ) : InjOn F.direction (F.region K t) := by
  intro u hu v hv he
  obtain ⟨y,hy⟩ := reaches_region hu
  have ht := active_of_bundle hs hk hy (F.direction_pos hu.1).1
  exact direction_inj (K := K) (hk.symm ▸ regular_parallel Y hs) ht
    (A := F.region K t) (fun _ h => h.2.1) (fun _ h => reaches_region h) hu hv he

end Dar.Boundary.Chart.Frame
