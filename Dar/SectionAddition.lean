module

public import Dar.SectionCoincidence

@[expose] public section

/-!
# Addition of parallel sections at common normals

A section of a sum contains the sum of the corresponding sections.
Where the full face projects injectively onto the parameter space
and meets both sections, the two exposed faces in the section plane
coincide. This gives the localized polynomial identity and the lower
bound on the corresponding area measure.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary.Chart.Frame
open Competitor

variable {n j : ℕ} {K L : ConvexBody (E n)} {u : U n} {F : Frame n j}
  {t q : F.Vᗮ} {y z : E j} {a b : ℝ}

theorem point_plus (F : Frame n j) (t q : F.Vᗮ) (y z : E j) :
    F.point (t+q) (y+z) = F.point t y + F.point q z := by
  simp only [point,map_add,Submodule.coe_add]
  abel

theorem point_scale (F : Frame n j) (t : F.Vᗮ) (y : E j) (a : ℝ) :
    F.point (a • t) (a • y) = a • F.point t y := by
  simp only [point,map_smul,Submodule.coe_smul_of_tower,smul_add]

theorem Active.add (ht : F.Active K t) (hq : F.Active L q) : F.Active (K+L) (t+q) := by
  obtain ⟨y,hy⟩ := ht
  obtain ⟨z,hz⟩ := hq
  have hsub : F.point q z +ᵥ (K : Set (E n)) ⊆ (↑(K+L) : Set (E n)) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,F.point q z,interior_subset hz,add_comm _ _⟩
  refine ⟨y+z,?_⟩
  change F.point (t+q) (y+z) ∈ _root_.interior (↑(K+L) : Set (E n))
  rw [point_plus]
  apply interior_mono hsub
  rw [interior_vadd]
  exact ⟨_,hy,add_comm _ _⟩

theorem Active.smul (ht : F.Active K t) (ha : 0 < a) : F.Active (a • K) (a • t) := by
  obtain ⟨y,hy⟩ := ht
  refine ⟨a • y,?_⟩
  change F.point (a • t) (a • y) ∈ _root_.interior (↑(a • K) : Set (E n))
  rw [point_scale,coe_smul,interior_smul₀ ha.ne']
  exact ⟨_,hy,rfl⟩

theorem Active.body_smul (ht : F.Active K t) (ha : 0 < a) :
    F.body (a • K) (a • t) = a • F.body K t := by
  apply ConvexBody.ext
  rw [coe_smul]
  ext z
  change z ∈ F.body (a • K) (a • t) ↔ _
  rw [(ht.smul ha).mem]
  constructor
  · intro h
    change F.point (a • t) z ∈ (↑(a • K) : Set (E n)) at h
    rw [coe_smul] at h
    obtain ⟨x,hx,he⟩ := h
    have h' := congrArg F.index he
    rw [map_smul,index_point] at h'
    have he' := smul_right_injective (F.Vᗮ) ha.ne' h'
    refine ⟨F.part x,ht.mem.mpr ?_,?_⟩
    · rw [← he',point_index]
      exact hx
    · have h'' := congrArg F.part he
      rw [map_smul,part_point] at h''
      exact h''
  · rintro ⟨y,hy,rfl⟩
    rw [point_scale]
    exact ⟨_,ht.mem.mp hy,rfl⟩

theorem reaches_smul (hu : u ∈ F.reaches K t) (ha : 0 < a) :
    u ∈ F.reaches (a • K) (a • t) := by
  obtain ⟨x,hx,hx'⟩ := reaches_iff.mp hu
  refine reaches_iff.mpr ⟨a • x,?_,by rw [map_smul,hx']⟩
  change a • x ∈ exposed (a • K) u
  rw [exposed_smul K u ha]
  exact ⟨x,hx,rfl⟩

theorem Active.sum_exposed (ht : F.Active K t) (hq : F.Active L q)
    (hk : u ∈ F.reaches K t) (hl : u ∈ F.reaches L q)
    (hi : InjOn F.index (exposed (K+L) u)) :
    exposed (F.body (K+L) (t+q)) (F.direction u) =
      exposed (F.body K t + F.body L q) (F.direction u) := by
  obtain ⟨y,hy⟩ := hk
  obtain ⟨z,hz⟩ := hl
  have hc : F.point (t+q) (y+z) ∈ exposed (K+L) u := by
    rw [point_plus,exposed_add]
    exact ⟨_,hy,_,hz,rfl⟩
  have he := (ht.add hq).singleton hc hi
  rw [exposed_add]
  apply Set.Subset.antisymm
  · rw [he,singleton_subset_iff]
    exact ⟨y,ht.bundle hy,z,hq.bundle hz,rfl⟩
  · rintro _ ⟨y',hy',z',hz',rfl⟩
    rw [(ht.add hq).exposed_mem (show u ∈ F.reaches (K+L) (t+q) from ⟨_,hc⟩),
      point_plus,exposed_add]
    exact ⟨_,(ht.exposed_mem (show u ∈ F.reaches K t from ⟨_,hy⟩)).mp hy',
      _,(hq.exposed_mem (show u ∈ F.reaches L q from ⟨_,hz⟩)).mp hz',rfl⟩

variable [NeZero j] {D : Set (U j)}

theorem Active.sum_area (ht : F.Active K t) (hq : F.Active L q) (hj : 2 ≤ j)
    (hd : MeasurableSet D) (h : ∀ v ∈ D, ∃ u : U n, F.direction u = v ∧
      u ∈ F.reaches K t ∧ u ∈ F.reaches L q ∧ InjOn F.index (exposed (K+L) u))
    (Z : ConvexBody (E j)) :
    (areaMeasure (j-1) (F.body (K+L) (t+q)+Z)).restrict D =
      (areaMeasure (j-1) (F.body K t + F.body L q + Z)).restrict D := by
  apply area_exposed_add hj (ht.add hq).body_full (Ellipsoid.full_add ht.body_full _) hd
  intro v hv
  obtain ⟨u,rfl,hk,hl,hi⟩ := h v hv
  exact ht.sum_exposed hq hk hl hi

theorem Active.weighted_area (ht : F.Active K t) (hq : F.Active L q) (hj : 2 ≤ j)
    (ha : 0 < a) (hb : 0 < b) (hd : MeasurableSet D)
    (h : ∀ v ∈ D, ∃ u : U n, F.direction u = v ∧ u ∈ F.reaches K t ∧ u ∈ F.reaches L q ∧
      InjOn F.index (exposed (a • K+b • L) u)) (Z : ConvexBody (E j)) :
    (areaMeasure (j-1) (F.body (a • K+b • L) (a • t+b • q)+Z)).restrict D =
      (areaMeasure (j-1) (a • F.body K t + b • F.body L q + Z)).restrict D := by
  rw [← ht.body_smul ha,← hq.body_smul hb]
  apply (ht.smul ha).sum_area (hq.smul hb) hj hd
  intro v hv
  obtain ⟨u,rfl,hk,hl,hi⟩ := h v hv
  exact ⟨u,rfl,reaches_smul hk ha,reaches_smul hl hb,hi⟩

theorem Active.area_lower (ht : F.Active K t) (hq : F.Active L q) (hj : 2 ≤ j)
    (ha : 0 < a) (hb : 0 < b) (hd : MeasurableSet D)
    (h : ∀ v ∈ D, ∃ u : U n, F.direction u = v ∧ u ∈ F.reaches K t ∧ u ∈ F.reaches L q ∧
      InjOn F.index (exposed (a • K+b • L) u)) :
    ENNReal.ofReal (a^(j-1)) • (areaMeasure (j-1) (F.body K t)).restrict D ≤
      (areaMeasure (j-1) (F.body (a • K+b • L) (a • t+b • q))).restrict D := by
  have he := ht.weighted_area hq hj ha hb hd h 0
  rw [add_zero,add_zero] at he
  rw [he,← Measure.restrict_smul,← Cut.areaMeasure_smul (by omega) _ ha]
  have hi : (_root_.interior (↑(a • F.body K t) : Set (E j))).Nonempty := by
    rw [← ht.body_smul ha]
    exact (ht.smul ha).body_full
  have hm := joint_mono hj hi (b • F.body L q)
  rw [joint_fst hj hi,joint_fst hj (Ellipsoid.full_add hi _)] at hm
  exact Measure.restrict_mono Subset.rfl hm

end Dar.Boundary.Chart.Frame
