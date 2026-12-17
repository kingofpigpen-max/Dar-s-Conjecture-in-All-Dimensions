module

public import Dar.GraphHeight

@[expose] public section

/-!
# Interpolation of centered section profiles
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise
namespace Dar.Boundary.Chart.Frame
open Competitor

variable {j n : ℕ} {F : Frame n j} {K L : ConvexBody (E n)}
  {u : U n} {x y : ℝ × F.Vᗮ} {a b : ℝ}

noncomputable def sectionPoint (F : Frame n j) (K L : ConvexBody (E n)) (u : U n)
    (x : ℝ × F.Vᗮ) := F.part (F.contact K L u x)

noncomputable def sectionBase (F : Frame n j) (K L : ConvexBody (E n)) (u : U n)
    (x : ℝ × F.Vᗮ) := shadow F.vertical (F.sectionAt K L x) (F.sectionPoint K L u x)

noncomputable def sectionHeight (F : Frame n j) (K L : ConvexBody (E n)) (u : U n)
    (x : ℝ × F.Vᗮ) :=
  height F.vertical (F.direction u) (F.sectionAt K L x) (F.sectionPoint K L u x)

noncomputable def sectionTilt [NeZero j] (F : Frame n j) (K L : ConvexBody (E n)) (u : U n)
    (x : ℝ × F.Vᗮ) :=
  tilt F.vertical (F.direction u) (F.sectionAt K L x) (F.sectionPoint K L u x)

theorem point_contact (hi : InjOn F.index (exposed (K+L) u)) (hx : x ∈ F.domain K L u) :
    F.point x.2 (F.sectionPoint K L u x) = F.contact K L u x := by
  have h := F.point_index (F.contact K L u x)
  rw [(contact_spec hi hx).2] at h
  exact h

theorem point_exposed (hi : InjOn F.index (exposed (K+L) u)) (hx : x ∈ F.domain K L u) :
    F.point x.2 (F.sectionPoint K L u x) ∈ exposed (blend K L x.1) u := by
  rw [point_contact hi hx]
  exact (contact_spec hi hx).1

theorem mem_sectionAt (hi : InjOn F.index (exposed (K+L) u)) (hx : x ∈ F.domain K L u)
    {z : E j} : z ∈ F.sectionAt K L x ↔ F.point x.2 z ∈ blend K L x.1 := by
  change z ∈ (F.body _ _ : Set (E j)) ↔ _
  rw [F.body_eq (show (F.slice x.2 (blend K L x.1 : Set (E n))).Nonempty from
    ⟨_,(point_exposed hi hx).1⟩)]
  rfl

theorem sectionPoint_mem (hi : InjOn F.index (exposed (K+L) u)) (hx : x ∈ F.domain K L u) :
    F.sectionPoint K L u x ∈ F.sectionAt K L x :=
  (mem_sectionAt hi hx).mpr (point_exposed hi hx).1

theorem contact_pair (hi : InjOn F.index (exposed (K+L) u))
    (hx : x ∈ F.domain K L u) (hy : y ∈ F.domain K L u)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    F.contact K L u (a • x+b • y) = a • F.contact K L u x + b • F.contact K L u y := by
  have hz := (F.convex_domain K L u) hx hy ha.le hb.le hab
  apply inj_blend hi (mem_domain.mp hz).1 (contact_spec hi hz).1
  · change _ ∈ exposed (blend K L (a*x.1+b*y.1)) u
    rw [blend_combo _ _ (mem_domain.mp hx).1 (mem_domain.mp hy).1 ha hb hab,
      exposed_add,exposed_smul _ _ ha,exposed_smul _ _ hb]
    exact ⟨_,⟨_,(contact_spec hi hx).1,rfl⟩,_,⟨_,(contact_spec hi hy).1,rfl⟩,rfl⟩
  rw [(contact_spec hi hz).2,map_add,map_smul,map_smul,(contact_spec hi hx).2,
    (contact_spec hi hy).2]
  rfl

theorem graphPoint_pair (hi : InjOn F.index (exposed (K+L) u))
    (hx : x ∈ F.domain K L u) (hy : y ∈ F.domain K L u)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    F.graphPoint K L u (a • x+b • y) =
      a • F.graphPoint K L u x + b • F.graphPoint K L u y := by
  simp only [graphPoint,contact_pair hi hx hy ha hb hab,map_add,map_smul]

theorem sectionAt_pair (hi : InjOn F.index (exposed (K+L) u))
    (hx : x ∈ F.domain K L u) (hy : y ∈ F.domain K L u)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    {z w : E j} (hz : z ∈ F.sectionAt K L x) (hw : w ∈ F.sectionAt K L y) :
    a • z+b • w ∈ F.sectionAt K L (a • x+b • y) := by
  apply (mem_sectionAt hi ((F.convex_domain K L u) hx hy ha.le hb.le hab)).mpr
  change F.point (a • x.2+b • y.2) _ ∈ blend K L (a*x.1+b*y.1)
  rw [point_plus,point_scale,point_scale,blend_combo _ _ (mem_domain.mp hx).1
    (mem_domain.mp hy).1 ha hb hab]
  exact ⟨_,⟨_,(mem_sectionAt hi hx).mp hz,rfl⟩,_,⟨_,(mem_sectionAt hi hy).mp hw,rfl⟩,rfl⟩

theorem fits (hi : InjOn F.index (exposed (K+L) u)) (hp : 0 < ⟪u.val,F.axis.val⟫)
    (hx : x ∈ F.domain K L u) (hy : y ∈ F.domain K L u)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    Sections.Fits a (F.sectionBase K L u x) (F.sectionHeight K L u x)
      (F.sectionBase K L u (a • x+b • y)) (F.sectionHeight K L u (a • x+b • y)) := by
  intro z hz
  unfold sectionBase at hz
  obtain ⟨hr,he⟩ := shadow_roof hz
  have hm := sectionAt_pair hi hx hy ha hb hab hr (sectionPoint_mem hi hy)
  have hd (w : E j) :
      a • w+b • F.sectionPoint K L u y-F.sectionPoint K L u (a • x+b • y) =
        a • (w-F.sectionPoint K L u x) := by
    simp only [sectionPoint,contact_pair hi hx hy ha hb hab,map_add,map_smul,smul_sub]
    abel
  have hq := congrArg (a • ·) he
  rw [← map_smul,← hd] at hq
  constructor
  · rw [sectionBase,shadow_eq]
    exact ⟨_,hm,hq⟩
  refine (height_le (F.direction_pos hp).2 hm hq).trans_eq ?_
  rw [← neg_sub,hd,inner_neg_right,real_inner_smul_right,sectionHeight,height,← neg_sub _ (F.sectionPoint K L u x),
    inner_neg_right]
  ring

end Dar.Boundary.Chart.Frame
