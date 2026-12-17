module

public import Dar.SectionDomain
public import Dar.EllipsoidRadius

@[expose] public section

/-!
# Addition parallel to the section plane

A summand in the plane of the sections leaves each transverse
coordinate unchanged, both for points and for normal bundles.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary.Chart.Frame
open Competitor

variable {n j : ℕ} {F : Frame n j} {K : ConvexBody (E n)}
  {Z : ConvexBody (E j)} {t : F.Vᗮ} {u : U n} {A : Set (U n)}

noncomputable def flat (F : Frame n j) (Z : ConvexBody (E j)) : ConvexBody (E n) :=
  Z.map F.lift.toContinuousLinearMap

theorem mem_flat {x : E n} : x ∈ F.flat Z ↔ ∃ y ∈ Z, F.lift y = x := by
  change x ∈ (↑(F.flat Z) : Set (E n)) ↔ _
  rw [flat,coe_map]
  rfl

theorem slice_add_flat (F : Frame n j) (K : ConvexBody (E n)) (Z : ConvexBody (E j)) (t : F.Vᗮ) :
    F.slice t (↑(K + F.flat Z)) = F.slice t K + (Z : Set (E j)) := by
  rw [coe_add]
  ext y
  constructor
  · rintro ⟨x,hx,v,hv,he⟩
    obtain ⟨z,hz,rfl⟩ := mem_flat.mp hv
    refine ⟨y-z,?_,z,hz,sub_add_cancel _ _⟩
    change F.point t (y-z) ∈ K
    have h : F.point t (y-z) = x := by
      apply add_right_cancel (b := F.lift z)
      rw [← F.point_add,sub_add_cancel]
      exact he.symm
    rwa [h]
  · rintro ⟨x,hx,z,hz,rfl⟩
    exact ⟨_,hx,_,mem_flat.mpr ⟨z,hz,rfl⟩,(F.point_add t x z).symm⟩

theorem Active.body_add_flat (ht : F.Active K t) (Z : ConvexBody (E j)) :
    F.body (K + F.flat Z) t = F.body K t + Z := by
  obtain ⟨x,hx⟩ := ht
  have h : (F.slice t K).Nonempty := ⟨x,show F.point t x ∈ K from interior_subset hx⟩
  have h' : (F.slice t (↑(K + F.flat Z))).Nonempty := by
    rw [slice_add_flat]
    exact h.add Z.nonempty
  apply SetLike.coe_injective
  rw [coe_add,F.body_eq h,F.body_eq h',slice_add_flat]

theorem flat_inner (F : Frame n j) (u : U n) (y : E j) :
    ⟪F.lift y,u.val⟫ = ‖F.part u.val‖ * ⟪y,(F.direction u).val⟫ := by
  rw [real_inner_comm,← F.part_inner,real_inner_comm (F.direction u).val y,← real_inner_smul_left,F.recover]

theorem h_flat (F : Frame n j) (Z : ConvexBody (E j)) (u : U n) :
    h (F.flat Z) u = ‖F.part u.val‖ * h Z (F.direction u) := by
  apply le_antisymm
  · apply innerSupportFun_le_iff.mpr
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_flat.mp hx
    rw [F.flat_inner]
    exact mul_le_mul_of_nonneg_left (Z.inner_le_innerSupportFun _ hy) (norm_nonneg _)
  obtain ⟨y,hy,he⟩ := Z.exists_mem_inner_eq_innerSupportFun (F.direction u).val
  have hh := (F.flat Z).inner_le_innerSupportFun u.val (mem_flat.mpr ⟨y,hy,rfl⟩)
  rw [F.flat_inner,he] at hh
  exact hh

theorem exposed_flat (hu : F.part u.val ≠ 0) :
    exposed (F.flat Z) u = F.lift '' exposed Z (F.direction u) := by
  ext x
  constructor
  · rintro ⟨hx,he⟩
    obtain ⟨y,hy,rfl⟩ := mem_flat.mp hx
    rw [F.flat_inner,F.h_flat] at he
    exact ⟨y,⟨hy,mul_left_cancel₀ (norm_ne_zero_iff.mpr hu) he⟩,rfl⟩
  · rintro ⟨y,⟨hy,he⟩,rfl⟩
    exact ⟨mem_flat.mpr ⟨y,hy,rfl⟩,by rw [F.flat_inner,F.h_flat,he]⟩

theorem reaches_add_flat (hu : F.part u.val ≠ 0) :
    u ∈ F.reaches (K + F.flat Z) t ↔ u ∈ F.reaches K t := by
  rw [reaches_iff,reaches_iff]
  constructor
  · rintro ⟨x,hx,ha⟩
    change x ∈ exposed _ _ at hx
    rw [exposed_add,exposed_flat hu] at hx
    obtain ⟨y,hy,_,⟨z,_,rfl⟩,rfl⟩ := hx
    exact ⟨y,hy,by simpa using ha⟩
  · rintro ⟨x,hx,ha⟩
    obtain ⟨y,hy,he⟩ := Z.exists_mem_inner_eq_innerSupportFun (F.direction u).val
    refine ⟨x+F.lift y,?_,by simp [ha]⟩
    change _ ∈ exposed _ _
    rw [exposed_add,exposed_flat hu]
    exact ⟨x,hx,_,⟨y,⟨hy,he⟩,rfl⟩,rfl⟩

theorem represented_add_flat (he : ∀ u ∈ A, 0 < ⟪u.val,F.axis.val⟫) :
    F.represented (K + F.flat Z) A t = F.represented K A t := by
  unfold represented
  congr 1
  ext u
  exact and_congr_right fun hu => reaches_add_flat (F.direction_pos (he u hu)).1

end Dar.Boundary.Chart.Frame
