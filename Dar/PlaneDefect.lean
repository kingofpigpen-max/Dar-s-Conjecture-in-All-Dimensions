module

public import Dar.PlanarSummand

@[expose] public section

/-!
# The support difference on a plane

Every pair of vectors lies in the orthogonal complement of a
subspace of codimension two. The disk comparison in that subspace
gives subadditivity along the two prescribed directions.
-/

open MeasureTheory Metric Set ConvexBody Convex
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary.Ellipsoid
open Competitor

variable {k : ℕ} {a : ℝ} {K Z : ConvexBody (E (k+2))}

theorem plane_through (x y : E (k+2)) :
    ∃ V : Submodule ℝ (E (k+2)), Module.finrank ℝ V = k ∧ x ∈ Vᗮ ∧ y ∈ Vᗮ := by
  classical
  let W := Submodule.span ℝ ({x,y} : Set (E (k+2)))
  have hm : Module.finrank ℝ W ≤ 2 := by
    apply (finrank_span_le_ncard {x,y} (finite_singleton y |>.insert x)).trans
    exact (Set.ncard_insert_le x {y}).trans (by simp)
  have hd := W.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hd
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank
    (show k ≤ Module.finrank ℝ Wᗮ by omega)
  let T := Submodule.span ℝ (Set.range v)
  let V := T.map Wᗮ.subtype
  have hs : W ≤ Vᗮ := Submodule.le_orthogonal_iff_le_orthogonal.mpr (Wᗮ.map_subtype_le T)
  refine ⟨V,?_,hs (Submodule.subset_span (by simp)),hs (Submodule.subset_span (by simp))⟩
  rw [show V = T.map Wᗮ.subtype from rfl,Submodule.finrank_map_subtype_eq,
    show T = _ from rfl,finrank_span_eq_card hv,Fintype.card_fin]

theorem projection_interior (V : Submodule ℝ (E (k+2))) (e : Vᗮ ≃ₗᵢ[ℝ] E 2)
    (hi : (0 : E (k+2)) ∈ interior (K : Set (E (k+2)))) :
    (interior (K.map (planeMap V e) : Set (E 2))).Nonempty := by
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  refine ⟨0,mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨δ,hδ,?_⟩)⟩
  rw [coe_map]
  intro y hy
  refine ⟨liftPlane V e y,h ?_,plane_lift V e y⟩
  rw [Metric.mem_ball,dist_zero_right,liftPlane,Submodule.norm_coe,e.symm.norm_map]
  simpa using hy

theorem TestOrder.defect (h : TestOrder a Z K) (ha : 0 < a)
    (hi : (0 : E (k+2)) ∈ interior (K : Set (E (k+2)))) (x y : E (k+2)) :
    K.innerSupportFun (x+y) - (a/2) * Z.innerSupportFun (x+y) ≤
      (K.innerSupportFun x - (a/2) * Z.innerSupportFun x) +
      (K.innerSupportFun y - (a/2) * Z.innerSupportFun y) := by
  obtain ⟨V,hV,hx,hy⟩ := plane_through x y
  have hd := V.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin,hV] at hd
  let e : Vᗮ ≃ₗᵢ[ℝ] E 2 := ((stdOrthonormalBasis ℝ Vᗮ).reindex
    (finCongr (show Module.finrank ℝ Vᗮ = 2 by omega))).repr
  have he := planar_defect (projection_interior V e hi) ha (h.perimeter V e ha.le hV)
    (e ⟨x,hx⟩) (e ⟨y,hy⟩)
  simp only [support_projection,liftPlane,map_add,e.symm_apply_apply,Submodule.coe_add] at he
  exact he

end Dar.Boundary.Ellipsoid
