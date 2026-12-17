module

public import Dar.GraphProjection

@[expose] public section

/-!
# Coordinates for parallel sections

The section plane is an isometric copy of Euclidean j-space. Its
orthogonal complement parametrizes the sections. A prescribed unit
direction in the plane serves as the vertical direction in both spaces.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor

structure Frame (n j : ℕ) where
  V : Submodule ℝ (E n)
  equiv : V ≃ₗᵢ[ℝ] E j
  vertical : U j

namespace Frame
variable {n j : ℕ} (F : Frame n j)

noncomputable def lift : E j →ₗᵢ[ℝ] E n :=
  F.V.subtypeₗᵢ.comp F.equiv.symm.toLinearIsometry

noncomputable def part : E n →L[ℝ] E j :=
  F.equiv.toContinuousLinearEquiv.toContinuousLinearMap.comp F.V.orthogonalProjectionOnto

noncomputable abbrev index := F.Vᗮ.orthogonalProjectionOnto

noncomputable def point (t : F.Vᗮ) (y : E j) : E n := t.val + F.lift y

noncomputable def axis : U n :=
  ⟨F.lift F.vertical.val,mem_sphere_zero_iff_norm.mpr
    ((F.lift.norm_map _).trans (mem_sphere_zero_iff_norm.mp F.vertical.property))⟩

theorem continuous_point (t : F.Vᗮ) : Continuous (F.point t) :=
  continuous_const.add F.lift.continuous

theorem isometry_point (t : F.Vᗮ) : Isometry (F.point t) :=
  (isometry_add_left t.val).comp F.lift.isometry

@[simp] theorem part_lift (y : E j) : F.part (F.lift y) = y := by
  change F.equiv (F.V.orthogonalProjectionOnto (F.equiv.symm y).val) = y
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,F.equiv.apply_symm_apply]

@[simp] theorem index_lift (y : E j) : F.index (F.lift y) = 0 :=
  Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
    (Submodule.le_orthogonal_orthogonal _ (F.equiv.symm y).property)

@[simp] theorem part_point (t : F.Vᗮ) (y : E j) : F.part (F.point t y) = y := by
  have ht : F.part t.val = 0 := by
    change F.equiv (F.V.orthogonalProjectionOnto t.val) = 0
    rw [Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal t.property,map_zero]
  rw [point,map_add,ht,part_lift,zero_add]

@[simp] theorem index_point (t : F.Vᗮ) (y : E j) : F.index (F.point t y) = t := by
  rw [point,map_add,index_lift,add_zero]
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self t

@[simp] theorem point_index (x : E n) : F.point (F.index x) (F.part x) = x := by
  change (F.Vᗮ.orthogonalProjectionOnto x).val +
    (F.equiv.symm (F.equiv (F.V.orthogonalProjectionOnto x))).val = x
  rw [F.equiv.symm_apply_apply,add_comm]
  exact Submodule.starProjection_add_starProjection_orthogonal _

theorem part_inner (x : E n) (y : E j) : ⟪F.part x,y⟫ = ⟪x,F.lift y⟫ := by
  change ⟪F.equiv (F.V.orthogonalProjectionOnto x),y⟫ = ⟪x,(F.equiv.symm y).val⟫
  rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    ← F.equiv.inner_map_map,F.equiv.apply_symm_apply]

theorem norm_sq (x : E n) : ‖x‖^2 = ‖F.part x‖^2 + ‖F.index x‖^2 := by
  change ‖x‖^2 = ‖F.equiv (F.V.orthogonalProjectionOnto x)‖^2 + ‖F.index x‖^2
  rw [F.equiv.norm_map]
  exact Submodule.norm_sq_eq_add_norm_sq_projection _ _

theorem point_add (t : F.Vᗮ) (y z : E j) :
    F.point t (y+z) = F.point t y + F.lift z := by
  rw [point,point,map_add,add_assoc]

noncomputable def direction (u : U n) : U j :=
  if h : F.part u.val ≠ 0 then
    ⟨NormedSpace.normalize (F.part u.val),mem_sphere_zero_iff_norm.mpr
      (NormedSpace.norm_normalize_eq_one_iff.mpr h)⟩
  else F.vertical

theorem direction_val {u : U n} (hu : F.part u.val ≠ 0) :
    (F.direction u).val = NormedSpace.normalize (F.part u.val) := by simp [direction,hu]

theorem recover (u : U n) : ‖F.part u.val‖ • (F.direction u).val = F.part u.val := by
  by_cases h : F.part u.val = 0
  · simp [h]
  rw [direction_val F h,NormedSpace.norm_smul_normalize]

theorem axis_inner (u : U n) :
    ⟪u.val,F.axis.val⟫ = ‖F.part u.val‖ * ⟪(F.direction u).val,F.vertical.val⟫ := by
  rw [← real_inner_smul_left,recover,part_inner]
  rfl

theorem direction_pos {u : U n} (h : 0 < ⟪u.val,F.axis.val⟫) :
    F.part u.val ≠ 0 ∧ 0 < ⟪(F.direction u).val,F.vertical.val⟫ := by
  rw [axis_inner] at h
  refine ⟨?_,pos_of_mul_pos_right h (norm_nonneg _)⟩
  intro he
  rw [he,norm_zero,zero_mul] at h
  exact h.false

theorem continuousOn_direction : ContinuousOn F.direction {u | F.part u.val ≠ 0} := by
  apply IsInducing.subtypeVal.continuousOn_iff.mpr
  have h := F.part.continuous.comp (show Continuous (fun u : U n => u.val) from continuous_subtype_val)
  exact (show ContinuousOn (fun u : U n => NormedSpace.normalize (F.part u.val))
    {u | F.part u.val ≠ 0} from (h.continuousOn.norm.inv₀
      (fun _ hu => norm_ne_zero_iff.mpr hu)).smul h.continuousOn).congr
        (fun _ hu => F.direction_val hu)

noncomputable def slice (t : F.Vᗮ) (S : Set (E n)) : Set (E j) := F.point t ⁻¹' S

theorem slice_convex (K : ConvexBody (E n)) (t : F.Vᗮ) :
    Convex ℝ (F.slice t (K : Set (E n))) := by
  intro x hx y hy a b ha hb he
  change F.point t (a • x+b • y) ∈ K
  have h : F.point t (a • x+b • y) = a • F.point t x + b • F.point t y := by
    rw [point,point,point,map_add,map_smul,map_smul,smul_add,smul_add,add_add_add_comm,
      ← add_smul,he,one_smul]
  rw [h]
  exact K.convex hx hy ha hb he

noncomputable def body (K : ConvexBody (E n)) (t : F.Vᗮ) : ConvexBody (E j) := by
  classical
  by_cases h : (F.slice t (K : Set (E n))).Nonempty
  · exact ⟨_,F.slice_convex K t,(F.isometry_point t).isClosedEmbedding.isCompact_preimage K.isCompact,h⟩
  · exact 0

theorem body_eq {K : ConvexBody (E n)} {t : F.Vᗮ}
    (h : (F.slice t (K : Set (E n))).Nonempty) :
    (F.body K t : Set (E j)) = F.slice t (K : Set (E n)) := by
  rw [body,dite_eq_left h]
  rfl

theorem volume_slices {S : Set (E n)} (hs : MeasurableSet S) :
    volume S = ∫⁻ t : F.Vᗮ, volume (F.slice t S) := by
  rw [Schwarz.volume_by_sections F.V hs]
  apply lintegral_congr
  intro t
  exact (F.equiv.symm.measurePreserving.measure_preimage
    (hs.preimage (measurable_const.add measurable_subtype_coe)).nullMeasurableSet).symm

theorem prism_slice (t : F.Vᗮ) (S : Set (E n)) :
    F.slice t (prism F.axis S) = prism F.vertical (F.slice t S) := by
  ext y
  constructor
  · rintro ⟨x,hx,r,hr,he⟩
    change x+r • F.lift F.vertical.val = F.point t y at he
    have h : F.point t (y-r • F.vertical.val) = x := by
      rw [point,map_sub,map_smul,← add_sub_assoc,← point,← he,add_sub_cancel_right]
    exact ⟨y-r • F.vertical.val,show F.point t (y-r • F.vertical.val) ∈ S from
      h.symm ▸ hx,r,hr,sub_add_cancel _ _⟩
  · rintro ⟨x,hx,r,hr,rfl⟩
    exact ⟨F.point t x,hx,r,hr,by rw [point_add,map_smul]; rfl⟩

end Frame
end Dar.Boundary.Chart
