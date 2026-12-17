module

public import Dar.SectionAreaFormula
public import Dar.FaceInterior
public import Dar.RollingPatch
public import Dar.ParallelOrder

@[expose] public section

/-!
# Exposed faces and localization of area

Equality of exposed faces on a Borel set of normal directions implies
equality of the restricted area measures. This remains true after
adding any common summand, even one of lower dimension.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor

variable {n j : ℕ} {K L X Y : ConvexBody (E n)} {u : U n} {a : ℝ}

theorem exposed_add (K L : ConvexBody (E n)) (u : U n) :
    exposed (K+L) u = exposed K u + exposed L u := by
  ext z
  constructor
  · rintro ⟨hz,he⟩
    change z ∈ (↑(K+L) : Set (E n)) at hz
    rw [coe_add] at hz
    obtain ⟨x,hx,y,hy,rfl⟩ := hz
    rw [h,innerSupportFun_add,inner_add_left] at he
    have hk := K.inner_le_innerSupportFun u.val hx
    have hl := L.inner_le_innerSupportFun u.val hy
    exact ⟨x,⟨hx,by unfold h; linarith⟩,y,⟨hy,by unfold h; linarith⟩,rfl⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact (show (u,x+y) ∈ bundle (K+L) by
      simpa only [one_smul] using bundle_add_summand (show (u,x) ∈ bundle K from hx)
        (show (u,y) ∈ bundle L from hy) zero_le_one)

theorem exposed_smul (K : ConvexBody (E n)) (u : U n) (ha : 0 < a) :
    exposed (a • K) u = a • exposed K u := by
  ext z
  constructor
  · rintro ⟨hz,he⟩
    change z ∈ (↑(a • K) : Set (E n)) at hz
    rw [coe_smul] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    rw [h,innerSupportFun_smul ha.le,real_inner_smul_left] at he
    exact ⟨_,⟨hx,mul_left_cancel₀ ha.ne' he⟩,rfl⟩
  · rintro ⟨x,⟨hx,he⟩,rfl⟩
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rw [h,innerSupportFun_smul ha.le,real_inner_smul_left,he]
    rfl

variable [NeZero n] {A : Set (U n)}

theorem area_exposed (hn : 2 ≤ n)
    (hi : (interior (K : Set (E n))).Nonempty) (hj : (interior (L : Set (E n))).Nonempty)
    (ha : MeasurableSet A) (he : ∀ u ∈ A, exposed K u = exposed L u) :
    (areaMeasure (n-1) K).restrict A = (areaMeasure (n-1) L).restrict A := by
  have hm : MeasurableSet ((Prod.fst : U n × E n → U n) ⁻¹' A) := ha.preimage measurable_fst
  rw [← joint_fst hn hi,← joint_fst hn hj,Measure.restrict_map measurable_fst ha,
    Measure.restrict_map measurable_fst ha]
  congr 1
  apply le_antisymm
  · apply joint_restrict_le hn hi hj hm hm
    filter_upwards [ae_frontier _] with x hx hu
    exact ⟨(he _ hu).subset (mem_bundle_iff.mpr (normal_spec hi hx)),hu⟩
  · apply joint_restrict_le hn hj hi hm hm
    filter_upwards [ae_frontier _] with x hx hu
    exact ⟨(he _ hu).symm.subset (mem_bundle_iff.mpr (normal_spec hj hx)),hu⟩

theorem area_exposed_add (hn : 2 ≤ n)
    (hi : (interior (K : Set (E n))).Nonempty) (hj : (interior (L : Set (E n))).Nonempty)
    (ha : MeasurableSet A) (he : ∀ u ∈ A, exposed K u = exposed L u) (Z : ConvexBody (E n)) :
    (areaMeasure (n-1) (K+Z)).restrict A = (areaMeasure (n-1) (L+Z)).restrict A := by
  apply area_exposed hn (Ellipsoid.full_add hi Z) (Ellipsoid.full_add hj Z) ha
  intro u hu
  rw [exposed_add,exposed_add,he u hu]

namespace Frame
variable {F : Frame n j} {t : F.Vᗮ} {y z : E j}

omit [NeZero n] in
theorem Active.exposed_mem (ht : F.Active K t) (hu : u ∈ F.reaches K t) :
    y ∈ exposed (F.body K t) (F.direction u) ↔ F.point t y ∈ exposed K u := by
  refine ⟨fun hy => ?_,fun hy => ht.bundle hy⟩
  obtain ⟨z,hz⟩ := hu
  have ez : ⟪z,(F.direction u).val⟫ = h (F.body K t) (F.direction u) := (ht.bundle hz).2
  have eq : ⟪u.val,F.point t y⟫ = ⟪u.val,F.point t z⟫ := by
    rw [inner_point,inner_point,← F.recover u,real_inner_smul_left,real_inner_smul_left,
      real_inner_comm y,real_inner_comm z,hy.2,ez]
  refine ⟨ht.mem.mp hy.1,?_⟩
  rw [real_inner_comm,eq,real_inner_comm]
  exact hz.2

omit [NeZero n] in
theorem Active.singleton (ht : F.Active K t) (hy : F.point t y ∈ exposed K u)
    (hi : InjOn F.index (exposed K u)) :
    exposed (F.body K t) (F.direction u) = {y} := by
  ext z
  rw [ht.exposed_mem (show u ∈ F.reaches K t from ⟨y,hy⟩),Set.mem_singleton_iff]
  refine ⟨fun hz => (F.isometry_point t).injective (hi hz hy (by simp)),?_⟩
  rintro rfl
  exact hy

omit [NeZero n] in
theorem direction_inj (hr : Regular K) (ht : F.Active K t)
    (hA : ∀ u ∈ A, InjOn F.index (exposed K u))
    (ha : ∀ u ∈ A, u ∈ F.reaches K t) : InjOn F.direction A := by
  intro u hu v hv he
  obtain ⟨y,hy⟩ := ha u hu
  obtain ⟨z,hz⟩ := ha v hv
  have hy' := ht.singleton (u := u) hy (hA u hu)
  rw [he,ht.singleton (u := v) hz (hA v hv),Set.singleton_eq_singleton_iff] at hy'
  subst z
  exact hr hy hz

end Frame
end Dar.Boundary.Chart
