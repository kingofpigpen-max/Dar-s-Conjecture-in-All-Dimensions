module

public import Dar.SupportPositive
public import Dar.EllipsoidRadius

@[expose] public section

/-!
# Inverting the radii of curvature in an orthonormal frame

Differentiate the Gauss map composed with the smooth support point.
The derivative of this composition is the orthogonal projection onto
the tangent plane. In projective coordinates this identifies the shape
operator with the inverse of the horizontal Hessian.
-/

open Set Metric ConvexBody Filter Topology Module
open scoped ContDiff Pointwise RealInnerProductSpace
namespace Dar.Boundary.Smoothing
open Competitor Forms.Projective Forms.Projective.Pole SmoothSummand

private theorem shape_radius {m : ℕ} {K Y : ConvexBody (E m)} {s : ℝ}
    {u : U m} {x : E m} (hk : K.IsC2Plus) (hs : 0 < s)
    (he : K = Y+s • unitBall m) (hx : (u,x) ∈ bundle K)
    (hd : DifferentiableAt ℝ (gauss Y) x) :
    (shape Y x).comp (SmoothSummand.radius K u.val) = Ellipsoid.unitDeriv u.val := by
  have h₀ := ne_zero_of_mem_unit_sphere u
  obtain rfl := (SmoothSummand.unique hk u x hx).symm
  have h := hd.hasFDerivAt.comp u.val (point_deriv hk u)
  apply h.unique
  apply (Ellipsoid.unitDeriv_spec h₀).congr_of_eventuallyEq
  filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds h₀] with z hz
  let v : U m := ⟨NormedSpace.normalize z,
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize_eq_one_iff.mpr hz)⟩
  have hq : point K v.val = point K z :=
    gradient_smul_of_pos (isC2Plus_iff.mp hk).1
      (fun x _ h => K.innerSupportFun_smul_of_nonneg x h) hz (inv_pos.mpr (norm_pos_iff.mpr hz))
  rw [Function.comp_apply,← hq]
  have hv := supporting hk v
  rw [he] at hv ⊢
  exact gauss_eq hs hv

variable {n : ℕ} [Fact (finrank ℝ (E (n+1+1)) = n+1+1)]
    (o : Orientation ℝ (E (n+1+1)) (Fin (n+1+1)))
    {K Y : ConvexBody (E (n+1+1))} {s : ℝ}
    {u : U (n+1+1)} {x : E (n+1+1)}

theorem horizontal_hessian (hk : K.IsC2Plus) (u : U (n+1+1)) :
    (horizontal o u).comp (hessian (K.innerSupportFun ∘ lift o u) 0) =
      (SmoothSummand.radius K u.val).comp (horizontal o u) := by
  have hs := isC2Plus_iff.mp hk
  have hc := fun (z : E (n+1+1)) (hz : z ≠ 0) =>
    hs.1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz)
  apply ContinuousLinearMap.ext
  intro a
  obtain ⟨b,hb⟩ := horizontal_surj o u (radius_tangent hk u (horizontal o u a))
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,← hb]
  apply congrArg (horizontal o u)
  apply ext_inner_right ℝ
  intro w
  rw [lift_hessian o u hc,show lift o u 0 = u.val by rw [lift,map_zero,add_zero],
    ← full_hessian (hc _ (ne_zero_of_mem_unit_sphere u)),← horizontal_inner o u b w,hb]
  rfl

theorem horizontal_projection (u : U (n+1+1)) (a : E (n+1+1)) :
    horizontal o u ((horizontal o u).adjoint a) = a-⟪u.val,a⟫ • u.val := by
  have hp : ⟪u.val,a-⟪u.val,a⟫ • u.val⟫ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp u.property,one_pow,mul_one,sub_self]
  obtain ⟨b,hb⟩ := horizontal_surj o u hp
  rw [← hb]
  apply congrArg (horizontal o u)
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left,← horizontal_inner o u b w,hb,
    inner_sub_left,real_inner_smul_left,horizontal_orthogonal,mul_zero,sub_zero]

theorem shape_inverse (hk : K.IsC2Plus) (hs : 0 < s)
    (he : K = Y+s • unitBall (n+1+1)) (hx : (u,x) ∈ bundle K)
    (hd : DifferentiableAt ℝ (gauss Y) x) :
    shape Y x = (horizontal o u).comp
      ((hessian (K.innerSupportFun ∘ lift o u) 0).inverse.comp (horizontal o u).adjoint) := by
  let R := hessian (K.innerSupportFun ∘ lift o u) 0
  have hi : R.IsInvertible := by
    apply hessian_invertible
    intro v hv
    have hc := (isC2Plus_iff.mp hk).1
    rw [lift_hessian o u (fun z hz => hc.contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds hz)),
      show lift o u 0 = u.val by rw [lift,map_zero,add_zero],
      ← full_hessian (hc.contDiffAt
        (isClosed_singleton.isOpen_compl.mem_nhds (ne_zero_of_mem_unit_sphere u)))]
    let w : (ℝ ∙ u.val)ᗮ := ⟨horizontal o u v,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (horizontal_orthogonal o u _)⟩
    apply (isC2Plus_iff.mp hk).2 u w
    intro h
    have h₀ : horizontal o u v = 0 := congrArg Subtype.val h
    have hv' := horizontal_inner o u v v
    rw [h₀,inner_zero_left] at hv'
    exact hv (inner_self_eq_zero.mp hv'.symm)
  have h₀ := shape_radius hk hs he hx hd
  rw [he] at hx
  have hn : shape Y x u.val = 0 := by
    have hg := shape_normal (show 0 < coreDist Y x by rw [coreDist_eq hs.le hx]; exact hs) hd
    rwa [gauss_eq hs hx] at hg
  have hq (v : Plane n) : shape Y x (horizontal o u (R v)) = horizontal o u v := by
    have hv : horizontal o u (R v) = SmoothSummand.radius K u.val (horizontal o u v) :=
      DFunLike.congr_fun (horizontal_hessian o hk u) v
    rw [hv,← ContinuousLinearMap.comp_apply,h₀,Ellipsoid.unitDeriv_apply,
      horizontal_orthogonal,zero_div,zero_smul,sub_zero,mem_sphere_zero_iff_norm.mp u.property,
      inv_one,one_smul]
  apply ContinuousLinearMap.ext
  intro a
  let b := (horizontal o u).adjoint a
  have hb : R (R.inverse b) = b := by
    have hs : Function.Surjective R := by
      obtain ⟨T,hT⟩ := hi
      rw [← hT]
      exact T.surjective
    obtain ⟨z,hz⟩ := hs b
    rw [hi.inverse_apply_eq.mpr hz.symm,hz]
  change shape Y x a = horizontal o u (R.inverse b)
  rw [← hq (R.inverse b),hb,horizontal_projection o u,map_sub,map_smul,hn,smul_zero,sub_zero]

end Dar.Boundary.Smoothing
