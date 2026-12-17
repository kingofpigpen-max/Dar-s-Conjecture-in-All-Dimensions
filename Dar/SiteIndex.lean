module

public import Dar.SectionSite
public import Dar.FacetShape

@[expose] public section

open Set MeasureTheory ConvexBody Filter Topology TopologicalSpace Module
open scoped Pointwise RealInnerProductSpace

namespace Dar.Boundary.Chart
open Competitor

variable {n j d : ℕ} {K L Y : ConvexBody (E n)} {u : U n}

/-!
# A transverse projection for each nonfacet normal

A countable dense family of linear maps supplies the kernels.
Orthogonal projection onto the complement of a chosen kernel is
an isomorphism on the direction of the face.
-/

variable {T : E n →L[ℝ] E d} {W : Submodule ℝ (E n)}

theorem transverse_index (ht : Function.Bijective (T.comp W.subtypeL)) :
    Function.Bijective (T.kerᗮ.orthogonalProjectionOnto.comp W.subtypeL) := by
  let P := T.kerᗮ.orthogonalProjectionOnto
  have he (x : E n) : T (P x).val = T x := by
    have hx : T.ker.starProjection x ∈ T.ker := Submodule.starProjection_apply_mem _ _
    rw [show P = _ from rfl,Submodule.orthogonalProjectionOnto_orthogonal]
    change T (x - T.ker.starProjection x) = T x
    rw [map_sub,show T (T.ker.starProjection x) = 0 from hx,sub_zero]
  have hi : Function.Injective (fun x : T.kerᗮ => T x.val) := by
    intro x y h
    have hm : x.val-y.val ∈ T.ker := by
      change T (x.val-y.val) = 0
      rw [map_sub,sub_eq_zero]
      exact h
    have hm' : x.val-y.val ∈ T.kerᗮ := T.kerᗮ.sub_mem x.property y.property
    exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ) |>.mp
      (Submodule.inner_right_of_mem_orthogonal hm hm')))
  constructor
  · intro x y hxy
    apply ht.1
    exact (he x.val).symm.trans ((congrArg (fun z : T.kerᗮ => T z.val) hxy).trans (he y.val))
  intro y
  obtain ⟨x,hx⟩ := ht.2 (T y.val)
  exact ⟨x,hi ((he x.val).trans hx)⟩

theorem transverse_dim (ht : Function.Bijective (T.comp W.subtypeL)) :
    finrank ℝ T.ker + d = n := by
  have hs : Function.Surjective T := fun y => by
    obtain ⟨x,hx⟩ := ht.2 y
    exact ⟨x.val,hx⟩
  have he := T.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin,add_comm] at he
  exact he

theorem transverse_normal
    (hi : Function.Bijective (T.kerᗮ.orthogonalProjectionOnto.comp
      (affineSpan ℝ (exposed K u)).direction.subtypeL)) : T.ker.orthogonalProjectionOnto u.val ≠ 0 := by
  intro h
  have hm : u.val ∈ T.kerᗮ := (Submodule.orthogonalProjectionOnto_eq_zero_iff).mp h
  obtain ⟨x,hx⟩ := hi.2 ⟨u.val,hm⟩
  have hd : (affineSpan ℝ (exposed K u)).direction ≤ LinearMap.ker (innerₗ _ u.val) := by
    rw [direction_affineSpan,vectorSpan,Submodule.span_le]
    rintro _ ⟨a,ha,b,hb,rfl⟩
    change ⟪u.val,a-b⟫ = 0
    rw [real_inner_comm,inner_sub_left,ha.2,hb.2,sub_self]
  have hz : ⟪u.val,x.val⟫ = 0 := hd x.property
  have he := T.kerᗮ.inner_orthogonalProjectionOnto_eq_of_mem_right (⟨u.val,hm⟩ : T.kerᗮ) x.val
  change T.kerᗮ.orthogonalProjectionOnto x.val = _ at hx
  rw [hx] at he
  change ⟪u.val,u.val⟫ = ⟪x.val,u.val⟫ at he
  rw [real_inner_comm u.val x.val,hz] at he
  exact ne_zero_of_mem_unit_sphere u (inner_self_eq_zero (𝕜 := ℝ) |>.mp he)

end Dar.Boundary.Chart
