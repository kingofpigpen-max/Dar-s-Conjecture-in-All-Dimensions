module

public import Dar.RollingNormal

@[expose] public section

/-!
# The support points of an ellipsoid

Take the image of the Euclidean unit ball under the adjoint of T.
The support function at u is the norm of T u. The face is a point
whenever T u is nonzero.
-/

open MeasureTheory Metric Set ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace Dar.Boundary.Ellipsoid
open Competitor ContinuousLinearMap

variable {n : ℕ} {T : E n →L[ℝ] E n} {u : U n} {x y : E n}


noncomputable def body (T : E n →L[ℝ] E n) : ConvexBody (E n) :=
  (unitBall n).map (adjoint T)

noncomputable def point (T : E n →L[ℝ] E n) (x : E n) : E n :=
  adjoint T (NormedSpace.normalize (T x))

theorem mem_body : y ∈ body T ↔ ∃ z, ‖z‖ ≤ 1 ∧ adjoint T z = y := by
  change y ∈ (↑(body T) : Set (E n)) ↔ _
  rw [body,coe_map,coe_unitBall]
  simp only [mem_image,Metric.mem_closedBall,dist_zero_right]

theorem zero_mem (T : E n →L[ℝ] E n) : 0 ∈ body T :=
  mem_body.mpr ⟨0,by simp,map_zero _⟩

theorem point_mem (h : T x ≠ 0) : point T x ∈ body T :=
  mem_body.mpr ⟨_,(NormedSpace.norm_normalize_eq_one_iff.mpr h).le,rfl⟩

private theorem unit_inner (hx : x ≠ 0) :
    ⟪NormedSpace.normalize x,x⟫ = ‖x‖ := by
  rw [NormedSpace.normalize,real_inner_smul_left,real_inner_self_eq_norm_sq]
  field_simp

theorem support (h : T x ≠ 0) : (body T).innerSupportFun x = ‖T x‖ := by
  apply le_antisymm
  · apply innerSupportFun_le_iff.mpr
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_body.mp hy
    rw [adjoint_inner_left]
    exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hz)
  · have hh := ConvexBody.inner_le_innerSupportFun x (point_mem h)
    rwa [point,adjoint_inner_left,unit_inner h] at hh

theorem supporting (h : T u.val ≠ 0) : (u,point T u.val) ∈ bundle (body T) := by
  refine ⟨point_mem h,?_⟩
  change ⟪point T u.val,u.val⟫ = (body T).innerSupportFun u.val
  rw [support h,point,adjoint_inner_left,unit_inner h]

theorem unique (h : T u.val ≠ 0) (hx : (u,x) ∈ bundle (body T)) :
    x = point T u.val := by
  have he : ⟪x,u.val⟫ = (body T).innerSupportFun u.val := hx.2
  obtain ⟨z,hz,rfl⟩ := mem_body.mp hx.1
  rw [support h,adjoint_inner_left] at he
  apply congrArg (adjoint T)
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  rw [norm_sub_sq_real,NormedSpace.norm_normalize_eq_one_iff.mpr h,
    NormedSpace.normalize,real_inner_smul_right,he,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  nlinarith [norm_nonneg z]

end Dar.Boundary.Ellipsoid
