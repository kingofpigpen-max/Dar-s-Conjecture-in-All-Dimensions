module

public import Dar.GraphCompare

@[expose] public section

/-!
# Recentering at the moving point of contact

The second difference of the height and the derivative of the tilt
are unaffected by the affine correction at the supporting plane.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor Sections

variable {j n : ℕ} {P : ConvexBody (E j)} {e v : U j} {y : E j}

section Derivative
variable [NeZero j]

theorem tilt_shift (e v : U j) (P : ConvexBody (E j)) (y : E j) (z : base e) :
    tilt e v P y z = tilt e e P 0 (z + project e y) + (slope e e - slope e v) := by
  rw [tilt,tilt,map_zero,add_zero]
  abel

theorem fderiv_tilt_shift (e v : U j) (P : ConvexBody (E j)) (y : E j) (z : base e) :
    fderiv ℝ (tilt e v P y) z = fderiv ℝ (tilt e e P 0) (z + project e y) := by
  rw [show tilt e v P y = fun a => tilt e e P 0 (a + project e y) + (slope e e - slope e v)
    from funext (tilt_shift _ _ _ _),fderiv_add_const,fderiv_comp_add_right]

theorem Frame.match_deriv {F : Frame n j} {K L : ConvexBody (E n)} {u v : U n}
    {x : ℝ × F.Vᗮ} (hi : InjOn F.index (exposed (K+L) v)) (hp : 0 < ⟪v.val,F.axis.val⟫)
    (hx : x ∈ F.domain K L v) (hd : F.Differentiated K L v x) :
    HasFDerivAt (F.sectionTilt K L u x)
      (congruence F.vertical (F.direction v) (F.sample K L v x))
      (F.graphPoint K L v x - F.graphPoint K L u x) := by
  let z := F.graphPoint K L v x - F.graphPoint K L u x
  have he : F.sectionTilt K L u x = fun a =>
      F.sectionTilt K L v x (a-z) + (slope F.vertical (F.direction v)-slope F.vertical (F.direction u)) := by
    ext1 a
    rw [sectionTilt,sectionTilt,tilt_shift,tilt_shift _ _ _ _ (a-z),
      show a - z + project F.vertical (F.sectionPoint K L v x) =
        a + project F.vertical (F.sectionPoint K L u x) by
          change a - (F.graphPoint K L v x - F.graphPoint K L u x) + F.graphPoint K L v x =
            a + F.graphPoint K L u x
          abel]
    abel
  rw [he]
  apply HasFDerivAt.add_const
  rw [hasFDerivAt_comp_sub,show _ - z = (0:base F.vertical) from sub_self z]
  exact deriv_sectionTilt hi hp hx hd

end Derivative

theorem vertical_self (e : U j) : 0 < ⟪e.val,e.val⟫ := by
  rw [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp e.property,one_pow]
  exact one_pos

theorem shadow_shift (e : U j) (P : ConvexBody (E j)) (y : E j) (z : base e) :
    project e y + z ∈ shadow e P 0 ↔ z ∈ shadow e P y := by
  simp only [shadow,mem_ofPred_eq,map_zero,add_zero,add_comm (project e y)]

theorem height_shift (hy : (v,y) ∈ bundle P) (hp : 0 < ⟪v.val,e.val⟫)
    {z : base e} (hz : z ∈ shadow e P y) :
    height e e P 0 (project e y+z) = height e v P y z +
      height e e P 0 (project e y) + ⟪slope e v,z⟫ := by
  have h := graph_displacement hp hz
  have hz' : ⟪e.val,z.val⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.property
  have h' := congrArg (fun a => ⟪e.val,a⟫) h
  have he : ⟪e.val,e.val⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp e.property,one_pow]
  simp only [incline_apply,inner_sub_right,hz',real_inner_smul_right,he,mul_one] at h'
  conv_lhs => rw [height,add_comm (project e y),map_zero,add_zero,he,div_one,
    inner_sub_right,inner_zero_right]
  conv_rhs => rhs; rw [slope_inner]
  conv_rhs => lhs; rhs; rw [height,map_zero,add_zero,roof_eq hy hp,he,div_one,
    inner_sub_right,inner_zero_right]
  linarith only [h']

theorem height_pair (hy : (v,y) ∈ bundle P) (hp : 0 < ⟪v.val,e.val⟫)
    {z : base e} (hz : z ∈ shadow e P y) (hw : -z ∈ shadow e P y) :
    height e e P 0 (project e y+z) + height e e P 0 (project e y-z) =
      height e v P y z + height e v P y (-z) + 2 * height e e P 0 (project e y) := by
  rw [sub_eq_add_neg,height_shift hy hp hz,height_shift hy hp hw,inner_neg_right]
  ring

theorem quarter_shift (hy : (v,y) ∈ bundle P) (hp : 0 < ⟪v.val,e.val⟫) (t : ℝ) :
    quarter (shadow e P 0) (height e e P 0) (project e y) t =
    project e y +ᵥ quarter (shadow e P y) (height e v P y) 0 t := by
  have hz : height e v P y 0 = 0 := by
    rw [height,zero_add,roof_eq hy hp,sub_self,inner_zero_right,zero_div]
  have he : Q (shadow e P 0) (height e e P 0) (project e y) t =
      Q (shadow e P y) (height e v P y) 0 t := by
    ext z
    simp only [Q,mem_ofPred_eq,zero_add,hz,mul_zero,sub_eq_add_neg,shadow_shift]
    apply and_congr_right
    intro h
    apply and_congr_right
    intro h'
    rw [← sub_eq_add_neg,height_pair hy hp h h']
    constructor <;> intro H <;> linarith
  rw [quarter,quarter,he,zero_vadd]

end Dar.Boundary.Chart
