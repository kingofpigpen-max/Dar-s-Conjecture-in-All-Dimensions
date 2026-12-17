module

public import Dar.SectionJoint

@[expose] public section

/-!
# Horizontal coordinates at a supporting point

The plane of coordinates is perpendicular to the vertical axis.
The tangent lift to the exposed plane is oblique. Both maps are
independent of the section parameters.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise
namespace Dar.Boundary.Chart
open Competitor ContinuousLinearMap

variable {j n : ℕ} {e v : U j}

noncomputable def incline (e v : U j) : base e →L[ℝ] E j :=
  (tangent e v).comp (base e).subtypeL

noncomputable def congruence (e v : U j) (W : E j →L[ℝ] E j) : base e →L[ℝ] base e :=
  ⟪v.val,e.val⟫⁻¹ • (incline e v).adjoint.comp (W.comp (incline e v))

theorem congruence_inner (e v : U j) (W : E j →L[ℝ] E j) (x y : base e) :
    ⟪congruence e v W x,y⟫ = ⟪v.val,e.val⟫⁻¹ * ⟪W (incline e v x),incline e v y⟫ := by
  rw [congruence,smul_apply,real_inner_smul_left,comp_apply,comp_apply,adjoint_inner_left]

theorem incline_apply (e v : U j) (x : base e) :
    incline e v x = x.val - (⟪v.val,x.val⟫ / ⟪v.val,e.val⟫) • e.val :=
  tangent_apply e v _

theorem incline_orthogonal (hp : 0 < ⟪v.val,e.val⟫) (x : base e) :
    ⟪v.val,incline e v x⟫ = 0 := by
  rw [incline_apply,inner_sub_right,real_inner_smul_right,div_mul_cancel₀ _ hp.ne',sub_self]

theorem project_incline (e v : U j) (x : base e) : project e (incline e v x) = x := by
  rw [incline_apply,sub_eq_add_neg,← neg_smul,project_point]

theorem incline_project (e : U j) {x : E j} (hp : 0 < ⟪v.val,e.val⟫) (hx : ⟪v.val,x⟫ = 0) :
    incline e v (project e x) = x := by
  have h := congrArg (tangent e v) (decompose e x)
  rw [map_add,map_smul,tangent_axis hp,smul_zero,add_zero,tangent_fixed e hx] at h
  exact h

noncomputable def slope (e v : U j) : base e :=
  ⟪v.val,e.val⟫⁻¹ • project e v.val

theorem project_inner (e : U j) (a : E j) (x : base e) :
    ⟪project e a,x⟫ = ⟪a,x.val⟫ := by
  rw [project,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]

theorem slope_inner (e v : U j) (x : base e) :
    ⟪slope e v,x⟫ = ⟪v.val,x.val⟫ / ⟪v.val,e.val⟫ := by
  rw [slope,real_inner_smul_left,project_inner,div_eq_mul_inv,mul_comm]

noncomputable def Frame.graphPoint (F : Frame n j) (K L : ConvexBody (E n)) (u : U n)
    (c : ℝ × F.Vᗮ) : base F.vertical :=
  project F.vertical (F.part (F.contact K L u c))

end Dar.Boundary.Chart
