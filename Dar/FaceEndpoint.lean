module

public import Dar.FaceSlide

@[expose] public section

/-!
# A measurable family of endpoints

A transverse section B of a body Y may select a unique point of a
given face of Y. The endpoints seen from this point form a Borel set
in normal and position coordinates.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary.Face
open Competitor

private theorem measurable_image {X Z : Type*}
    [TopologicalSpace X] [SigmaCompactSpace X]
    [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {D : Set X} (hd : IsClosed D) {g : X → ℝ} (hg : Continuous g)
    {f : X → Z} (hf : Continuous f) :
    MeasurableSet (f '' (D ∩ {x | 0 < g x})) := by
  obtain ⟨r,_,hr,hz⟩ := exists_seq_strictAnti_tendsto' (show (0:ℝ) < 1 by norm_num)
  have he : D ∩ {x | 0 < g x} = ⋃ i, D ∩ {x | r i ≤ g x} := by
    ext x
    constructor
    · rintro ⟨hx,hx'⟩
      obtain ⟨i,hi⟩ := (hz.eventually (gt_mem_nhds hx')).exists
      exact Set.mem_iUnion.mpr ⟨i,hx,le_of_lt hi⟩
    · intro h
      obtain ⟨i,hx,hx'⟩ := Set.mem_iUnion.mp h
      exact ⟨hx,(hr i).1.trans_le hx'⟩
  rw [he,image_iUnion]
  apply MeasurableSet.iUnion
  intro i
  have h := isSigmaCompact_univ.of_isClosed_subset
    (hd.inter (isClosed_le (continuous_const (y := r i)) hg)) (subset_univ _)
  obtain ⟨K,hK,hK'⟩ := h.image hf
  rw [← hK']
  exact MeasurableSet.iUnion fun j => (hK j).measurableSet

variable {n : ℕ} {Y B : ConvexBody (E n)} {x : E n} {u : U n}

def multiple (B : ConvexBody (E n)) : Set (U n) :=
  {u | ∃ y z, (u,y) ∈ bundle B ∧ (u,z) ∈ bundle B ∧ 0 < dist y z}

def between (Y B : ConvexBody (E n)) : Set (U n × E n) :=
  {p | ∃ y z, (p.1,y) ∈ bundle B ∧ (p.1,z) ∈ bundle Y ∧ p.2 ∈ openSegment ℝ y z}

def endpoint (Y B : ConvexBody (E n)) : Set (U n × E n) :=
  {p | h Y p.1 = h B p.1 ∧ p.1 ∉ multiple B ∧ p ∉ between Y B}

theorem measurable_multiple (B : ConvexBody (E n)) : MeasurableSet (multiple B) := by
  let D := {p : U n × E n × E n | (p.1,p.2.1) ∈ bundle B ∧ (p.1,p.2.2) ∈ bundle B}
  let g := fun p : U n × E n × E n => dist p.2.1 p.2.2
  have hd : IsClosed D := ((bundle_closed B).preimage (by fun_prop :
    Continuous fun p : U n × E n × E n => (p.1,p.2.1))).inter
      ((bundle_closed B).preimage (by fun_prop))
  have he : multiple B = Prod.fst '' (D ∩ {p | 0 < g p}) := by
    ext u
    constructor
    · rintro ⟨y,z,hy,hz,h⟩
      exact ⟨(u,y,z),⟨⟨hy,hz⟩,h⟩,rfl⟩
    · rintro ⟨⟨u,y,z⟩,⟨⟨hy,hz⟩,h⟩,rfl⟩
      exact ⟨y,z,hy,hz,h⟩
  rw [he]
  exact measurable_image hd (show Continuous g by unfold g; fun_prop) continuous_fst

theorem measurable_between (Y B : ConvexBody (E n)) : MeasurableSet (between Y B) := by
  let D := {p : (U n × E n × E n) × ℝ |
    (p.1.1,p.1.2.1) ∈ bundle B ∧ (p.1.1,p.1.2.2) ∈ bundle Y}
  let g := fun p : (U n × E n × E n) × ℝ => min p.2 (1-p.2)
  let f := fun p : (U n × E n × E n) × ℝ =>
    (p.1.1,(1-p.2) • p.1.2.1 + p.2 • p.1.2.2)
  have hd : IsClosed D := ((bundle_closed B).preimage (by fun_prop :
    Continuous fun p : (U n × E n × E n) × ℝ => (p.1.1,p.1.2.1))).inter
      ((bundle_closed Y).preimage (by fun_prop))
  have he : between Y B = f '' (D ∩ {p | 0 < g p}) := by
    ext ⟨u,x⟩
    constructor
    · rintro ⟨y,z,hy,hz,h⟩
      change x ∈ openSegment ℝ y z at h
      rw [openSegment_eq_image] at h
      obtain ⟨a,ha,rfl⟩ := h
      exact ⟨((u,y,z),a),⟨⟨hy,hz⟩,lt_min ha.1 (sub_pos.mpr ha.2)⟩,rfl⟩
    · rintro ⟨⟨⟨u,y,z⟩,a⟩,⟨⟨hy,hz⟩,h⟩,he⟩
      change 0 < min a (1-a) at h
      obtain ⟨ha,hb⟩ := lt_min_iff.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨y,z,hy,hz,1-a,a,hb,ha,sub_add_cancel _ _,rfl⟩
  rw [he]
  exact measurable_image hd (show Continuous g by unfold g; fun_prop)
    (show Continuous f by unfold f; fun_prop)

theorem measurable_endpoint (Y B : ConvexBody (E n)) : MeasurableSet (endpoint Y B) :=
  (isClosed_eq ((Convex.continuous_innerSupportFun_sphere Y).comp continuous_fst)
    ((Convex.continuous_innerSupportFun_sphere B).comp continuous_fst)).measurableSet.inter
      (((measurable_multiple B).compl.preimage measurable_fst).inter
        (measurable_between Y B).compl)

theorem endpoint_unique {y z : E n} (hx : (u,x) ∈ endpoint Y B)
    (hy : (u,y) ∈ bundle B) (hz : (u,z) ∈ bundle B) : y = z :=
  by_contra fun h => hx.2.1 ⟨y,z,hy,hz,dist_pos.mpr h⟩

theorem endpoint_shared {y : E n} (hB : B ≤ Y) (hx : (u,x) ∈ endpoint Y B)
    (hy : (u,y) ∈ bundle B) : (u,y) ∈ bundle Y :=
  ⟨hB hy.1,hy.2.trans hx.1.symm⟩

end Dar.Boundary.Face
