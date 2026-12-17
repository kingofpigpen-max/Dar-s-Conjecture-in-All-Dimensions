module

public import Dar.GraphCoordinates
public import Dar.SectionComparison

@[expose] public section

/-!
# The centered profile of a section

Heights are measured vertically from the supporting plane, so the
displacement of the graph is the tangent displacement less the
height times the vertical unit vector.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise
namespace Dar.Boundary.Chart
open Competitor

variable {j : ℕ} {e v : U j} {K : ConvexBody (E j)} {y z : E j} {x : base e}

noncomputable def roof (e : U j) (K : ConvexBody (E j)) (x : base e) : E j := by
  classical
  let S := (K : Set (E j)) ∩ project e ⁻¹' {x}
  have hc : IsCompact S :=
    K.isCompact.inter_right (isClosed_singleton.preimage (project e).continuous)
  exact if h : S.Nonempty then
    (hc.exists_isMaxOn h (show ContinuousOn (fun z => ⟪e.val,z⟫) S by fun_prop)).choose else 0

theorem roof_spec (hx : x ∈ project e '' (K : Set (E j))) :
    roof e K x ∈ K ∧ project e (roof e K x) = x ∧
      ∀ z ∈ K, project e z = x → ⟪e.val,z⟫ ≤ ⟪e.val,roof e K x⟫ := by
  obtain ⟨z,hz,rfl⟩ := hx
  have h : ((K : Set (E j)) ∩ project e ⁻¹' {project e z}).Nonempty := ⟨z,hz,rfl⟩
  unfold roof
  simp only [dite_eq_left h]
  have hc : IsCompact ((K : Set (E j)) ∩ project e ⁻¹' {project e z}) :=
    K.isCompact.inter_right (isClosed_singleton.preimage (project e).continuous)
  have hs := (hc.exists_isMaxOn h (show ContinuousOn (fun a => ⟪e.val,a⟫) _ by fun_prop)).choose_spec
  exact ⟨hs.1.1,hs.1.2,fun a ha he => hs.2 ⟨ha,he⟩⟩

theorem roof_inner (hp : 0 < ⟪v.val,e.val⟫) (hz : z ∈ K) :
    ⟪v.val,z⟫ ≤ ⟪v.val,roof e K (project e z)⟫ := by
  have h := roof_spec (show project e z ∈ project e '' (K : Set (E j)) from ⟨z,hz,rfl⟩)
  have hd (a : E j) : ⟪v.val,a⟫ =
      ⟪v.val,(project e a).val⟫ + ⟪e.val,a⟫ * ⟪v.val,e.val⟫ := by
    rw [← real_inner_smul_right,← inner_add_right,decompose]
  rw [hd z,hd (roof e K (project e z)),h.2.1]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (h.2.2 z hz rfl) hp.le) _

theorem roof_eq (hy : (v,y) ∈ bundle K) (hp : 0 < ⟪v.val,e.val⟫) :
    roof e K (project e y) = y := by
  have hy' := (mem_bundle_iff.mp hy).mem
  have h := roof_spec (show project e y ∈ project e '' (K : Set (E j)) from ⟨y,hy',rfl⟩)
  have hle := (mem_bundle_iff.mp hy).inner_le h.1
  have h₁ : ⟪e.val,roof e K (project e y)⟫ ≤ ⟪e.val,y⟫ := by
    have hd (a : E j) : ⟪v.val,a⟫ =
        ⟪v.val,(project e a).val⟫ + ⟪e.val,a⟫ * ⟪v.val,e.val⟫ := by
      rw [← real_inner_smul_right,← inner_add_right,decompose]
    rw [hd _,hd y,h.2.1] at hle
    exact le_of_mul_le_mul_right (le_of_add_le_add_left hle) hp
  exact (decompose e _).symm.trans (by rw [h.2.1,h₁.antisymm (h.2.2 y hy' rfl),decompose])

def shadow (e : U j) (K : ConvexBody (E j)) (y : E j) : Set (base e) :=
  {x | x + project e y ∈ project e '' (K : Set (E j))}

noncomputable def height (e v : U j) (K : ConvexBody (E j)) (y : E j) (x : base e) : ℝ :=
  ⟪v.val,y-roof e K (x+project e y)⟫ / ⟪v.val,e.val⟫

noncomputable def tilt [NeZero j] (e v : U j) (K : ConvexBody (E j)) (y : E j)
    (x : base e) : base e :=
  slope e (normal K (roof e K (x+project e y))) - slope e v


theorem shadow_eq (e : U j) (K : ConvexBody (E j)) (y : E j) :
    shadow e K y = (fun z => project e (z-y)) '' (K : Set (E j)) := by
  ext x
  simp only [shadow,mem_ofPred_eq,mem_image,map_sub,sub_eq_iff_eq_add]

theorem shadow_compact (e : U j) (K : ConvexBody (E j)) (y : E j) :
    IsCompact (shadow e K y) := by
  rw [shadow_eq]
  exact K.isCompact.image ((project e).continuous.comp (continuous_id'.sub continuous_const))

theorem shadow_convex (e : U j) (K : ConvexBody (E j)) (y : E j) :
    Convex ℝ (shadow e K y) := by
  rw [shadow_eq]
  rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ a b ha hb hab
  refine ⟨_,K.convex hz hw ha hb hab,?_⟩
  rw [← map_smul,← map_smul,← map_add]
  rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]

theorem shadow_roof (hx : x ∈ shadow e K y) :
    roof e K (x+project e y) ∈ K ∧ project e (roof e K (x+project e y)-y) = x := by
  have h := roof_spec hx
  exact ⟨h.1,by rw [map_sub,h.2.1,add_sub_cancel_right]⟩

theorem height_le (hp : 0 < ⟪v.val,e.val⟫) (hz : z ∈ K) (hx : project e (z-y) = x) :
    height e v K y x ≤ ⟪v.val,y-z⟫ / ⟪v.val,e.val⟫ := by
  rw [height,← hx,map_sub,sub_add_cancel,inner_sub_right,inner_sub_right]
  exact div_le_div_of_nonneg_right (sub_le_sub_left (roof_inner hp hz) _) hp.le

theorem graph_displacement (hp : 0 < ⟪v.val,e.val⟫) (hx : x ∈ shadow e K y) :
    roof e K (x+project e y) - y = incline e v x - height e v K y x • e.val := by
  have h := congrArg (tangent e v) (decompose e (roof e K (x+project e y)-y))
  rw [map_add,map_smul,tangent_axis hp,smul_zero,add_zero,(shadow_roof hx).2,
    tangent_apply e v (roof _ _ _-y)] at h
  rw [height,← neg_sub _ y,inner_neg_right,neg_div,neg_smul]
  change _ = tangent e v x.val - _
  rw [h,sub_neg_eq_add,sub_add_cancel]

theorem height_convex (K : ConvexBody (E j)) (y : E j) (hp : 0 < ⟪v.val,e.val⟫) :
    ConvexOn ℝ (shadow e K y) (height e v K y) := by
  refine ⟨shadow_convex _ _ _,?_⟩
  intro x hx z hz a b ha hb hab
  obtain ⟨hx',he⟩ := shadow_roof hx
  obtain ⟨hz',hf⟩ := shadow_roof hz
  refine (height_le hp (K.convex hx' hz' ha hb hab) ?_).trans ?_
  · rw [map_sub] at he hf
    rw [map_sub,map_add,map_smul,map_smul,eq_add_of_sub_eq he,eq_add_of_sub_eq hf,
      smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul,add_sub_cancel_right]
  simp only [height,inner_sub_right,inner_add_right,real_inner_smul_right,smul_eq_mul]
  field_simp
  linear_combination -⟪v.val,y⟫ * hab

theorem height_lower (K : ConvexBody (E j)) (y : E j) (hp : 0 < ⟪v.val,e.val⟫) :
    LowerSemicontinuousOn (height e v K y) (shadow e K y) := by
  rw [lowerSemicontinuousOn_iff_preimage_Iic]
  intro b
  let S := (K : Set (E j)) ∩ {z | ⟪v.val,y-z⟫ / ⟪v.val,e.val⟫ ≤ b}
  have hc : IsCompact S := K.isCompact.inter_right (isClosed_le (by fun_prop) continuous_const)
  refine ⟨(fun z => project e (z-y)) '' S,(hc.image (by fun_prop)).isClosed,?_⟩
  ext x
  apply and_congr_right
  intro hx
  constructor
  · intro hh
    exact ⟨_,⟨(shadow_roof hx).1,hh⟩,(shadow_roof hx).2⟩
  rintro ⟨z,hz,he⟩
  exact (height_le hp hz.1 he).trans hz.2

theorem height_strict (hp : 0 < ⟪v.val,e.val⟫) (he : exposed K v = {y})
    (hx : x ≠ 0) (hx' : x ∈ shadow e K y) : 0 < height e v K y x := by
  have hy : (v,y) ∈ bundle K := show y ∈ exposed K v from he.symm ▸ mem_singleton _
  obtain ⟨hz,heq⟩ := shadow_roof hx'
  apply div_pos _ hp
  rw [inner_sub_right]
  apply sub_pos.mpr
  refine ((mem_bundle_iff.mp hy).inner_le hz).lt_of_ne ?_
  intro h
  have h₁ : roof e K (x+project e y) ∈ exposed K v := ⟨hz,by rw [real_inner_comm]; exact h.trans ((real_inner_comm _ _).trans hy.2)⟩
  rw [he,mem_singleton_iff] at h₁
  rw [h₁,sub_self,map_zero] at heq
  exact hx heq.symm

end Dar.Boundary.Chart
