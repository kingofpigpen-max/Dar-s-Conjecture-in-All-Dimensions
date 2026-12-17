module

public import Dar.SmoothGeometry
public import Dar.GaugePotential
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

/-!
# Smoothness of the normal on rays

At a support point with normal u, a local parametrization of
the punctured body is given by the support point in direction z
multiplied by the scalar product of u and z. Its derivative is
invertible by the positive radii of curvature and the strictly
positive support height.
-/

open Set ConvexBody Filter Topology Module
open scoped ContDiff Pointwise RealInnerProductSpace

namespace Dar.Boundary.Smoothing

open Competitor Forms.Projective Forms.Projective.Pole SmoothSummand

noncomputable section

variable {n : ℕ} {K Y : ConvexBody (E n)} {s : ℝ}
  (hi : (0:E n) ∈ interior (K : Set (E n))) (hs : 0 < s) (he : K = Y+s • unitBall n)
  (hk : K.IsC2Plus) (hc : SmoothAway K.innerSupportFun) {x : E n}

def rayGauss (K : ConvexBody (E n)) (x : E n) :=
  NormedSpace.normalize (gradient (potential K) x)

variable [NeZero n]

include hi hs he in
theorem rayGauss_eq (hx : x ≠ 0) : rayGauss K x = (normal K (radial K x)).val := by
  have hp := radial_gauge_pos hi hx
  have hf := radial_mem_frontier hi hx
  have h := gradient_ray hi hs he hf hp
  rw [gauge_radial hi hx] at h
  rw [rayGauss,h,NormedSpace.normalize_smul_of_pos (div_pos hp (normal_inner_pos hi hf))]
  exact NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp
    (normal K (radial K x)).property)

include hi hs he in
theorem rayGauss_radial (hx : x ≠ 0) : rayGauss K x = gauss Y (radial K x) :=
  (rayGauss_eq hi hs he hx).trans (frontier_gauss hi hs he (radial_mem_frontier hi hx)).symm

include hi hs he in
theorem radial_derivative (hx : x ∈ frontier (K : Set (E n))) (v : E n) :
    fderiv ℝ (radial K) x v = v - (⟪v,(normal K x).val⟫ / ⟪x,(normal K x).val⟫) • x := by
  have hn : x ≠ 0 := fun h => hx.2 (h.symm ▸ hi)
  have hg := hasFDerivAt_gauge_parallel hi hs he hn
  have hr : DifferentiableAt ℝ (radial K) x :=
    (hg.differentiableAt.inv (radial_gauge_pos hi hn).ne').smul differentiableAt_id
  have hI : HasFDerivAt id
      (gauge (K : Set (E n)) x • fderiv ℝ (radial K) x +
       (coneCovector K x).smulRight (radial K x)) x := by
    apply (hg.fun_smul hr.hasFDerivAt).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hn] with b hb using (gauge_radial hi hb).symm
  have hv := DFunLike.congr_fun (hI.unique (hasFDerivAt_id _)) v
  change gauge (K : Set (E n)) x • fderiv ℝ (radial K) x v +
    (coneCovector K x v) • radial K x = v at hv
  rw [(gauge_eq_one_iff_mem_frontier K.convex (mem_interior_iff_mem_nhds.mp hi)).mpr hx,
    one_smul,coneCovector,radial_fixed hi hx,_root_.smul_apply,smul_eq_mul,
    innerSL_apply_apply,real_inner_comm x _,real_inner_comm v _,← div_eq_inv_mul] at hv
  exact eq_sub_of_add_eq hv

include hi hs he in
theorem rayGauss_deriv (_hk : K.IsC2Plus) (_hc : SmoothAway K.innerSupportFun)
    (hx : x ∈ frontier (K : Set (E n)))
    (hd : DifferentiableAt ℝ (gauss Y) x) (v : E n) :
    fderiv ℝ (rayGauss K) x v = shape Y x v -
      (⟪v,(normal K x).val⟫ / ⟪x,(normal K x).val⟫) • shape Y x x := by
  have hn : x ≠ 0 := fun h => hx.2 (h.symm ▸ hi)
  have hg := hasFDerivAt_gauge_parallel hi hs he hn
  have hr : DifferentiableAt ℝ (radial K) x :=
    (hg.differentiableAt.inv (radial_gauge_pos hi hn).ne').smul differentiableAt_id
  have h : rayGauss K =ᶠ[𝓝 x] gauss Y ∘ radial K := by
    filter_upwards [eventually_ne_nhds hn] with y hy using rayGauss_radial hi hs he hy
  have hd' : DifferentiableAt ℝ (gauss Y) (radial K x) := by rwa [radial_fixed hi hx]
  rw [h.fderiv_eq,fderiv_comp x hd' hr,ContinuousLinearMap.comp_apply,radial_fixed hi hx,
    radial_derivative hi hs he hx,map_sub,map_smul]
  rfl

private def rayChart (K : ConvexBody (E n)) (u : U n) (z : E n) :=
  ⟪u.val,z⟫ • point K z

omit [NeZero n] in
private theorem inner_one (u : U n) : ⟪u.val,u.val⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp u.property,one_pow]

omit [NeZero n] in
private theorem rayChart_center (K : ConvexBody (E n)) (u : U n) :
    rayChart K u u.val = point K u.val := by rw [rayChart,inner_one,one_smul]

omit [NeZero n] in
include hc in
private theorem chart_smooth (u : U n) :
    ContDiffAt ℝ ∞ (rayChart K u) u.val := by
  have hf := (hc _ (ne_zero_of_mem_unit_sphere u)).fderiv_right (m := ∞) (by simp)
  let T : (E n →L[ℝ] ℝ) →L[ℝ] E n :=
    (InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hp : ContDiffAt ℝ ∞ (point K) u.val := T.contDiff.contDiffAt.comp _ hf
  exact (innerSL ℝ u.val).contDiff.contDiffAt.smul hp

omit [NeZero n] in
include hi hk in
private theorem chart_invertible (u : U n) :
    ∃ D : E n ≃L[ℝ] E n, HasFDerivAt (rayChart K u) D.toContinuousLinearMap u.val := by
  let R := SmoothSummand.radius K u.val
  let M := R + (innerSL ℝ u.val).smulRight (point K u.val)
  have hM : HasFDerivAt (rayChart K u) M u.val := by
    have h := (innerSL ℝ u.val).hasFDerivAt.fun_smul (point_deriv hk u)
    rw [innerSL_apply_apply,inner_one,one_smul] at h
    exact h
  have h₀ : 0 < ⟪u.val,point K u.val⟫ := by
    have h := interior_lt_h hi u
    rw [inner_zero_left] at h
    rw [real_inner_comm]
    exact h.trans_eq (supporting hk u).2.symm
  have hm (v : E n) (hv : M v = 0) : v = 0 := by
    change R v + ⟪u.val,v⟫ • point K u.val = 0 at hv
    have ht := congrArg (fun w => ⟪u.val,w⟫) hv
    simp only [inner_add_right,real_inner_smul_right,R,radius_tangent hk,zero_add,
      inner_zero_right] at ht
    have hv₀ := (mul_eq_zero.mp ht).resolve_right h₀.ne'
    rw [hv₀,zero_smul,add_zero] at hv
    by_contra hn
    let w : (ℝ ∙ u.val)ᗮ := ⟨v,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv₀⟩
    have hn' : w ≠ 0 := fun h => hn (congrArg Subtype.val h)
    have h := (isC2Plus_iff.mp hk).2 u w hn'
    change 0 < ⟪R v,v⟫ at h
    rw [hv,inner_zero_left] at h
    exact lt_irrefl _ h
  have hj : Function.Injective M := fun a b h =>
    sub_eq_zero.mp (hm (a-b) (by rw [map_sub,h,sub_self]))
  exact ⟨(LinearEquiv.ofInjectiveEndo M.toLinearMap hj).toContinuousLinearEquiv,hM⟩

include hi hs he hk in
private theorem rayChart_normal (u : U n) :
    rayGauss K ∘ rayChart K u =ᶠ[𝓝 u.val] NormedSpace.normalize := by
  have ho : IsOpen {z : E n | 0 < ⟪u.val,z⟫} :=
    isOpen_lt continuous_const (innerSL ℝ u.val).continuous
  have hu : 0 < ⟪u.val,u.val⟫ := by rw [inner_one]; exact zero_lt_one
  filter_upwards [ho.mem_nhds hu,eventually_ne_nhds (ne_zero_of_mem_unit_sphere u)] with z hz hz'
  let v : U n := ⟨NormedSpace.normalize z,
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize_eq_one_iff.mpr hz')⟩
  have hq : point K v.val = point K z :=
    gradient_smul_of_pos (isC2Plus_iff.mp hk).1
      (fun x _ h => K.innerSupportFun_smul_of_nonneg x h) hz' (inv_pos.mpr (norm_pos_iff.mpr hz'))
  have hp := supporting hk v
  have hf := (mem_bundle_iff.mp hp).mem_frontier
  have hn : point K v.val ≠ 0 := fun h => hf.2 (h.symm ▸ hi)
  rw [Function.comp_apply,rayChart,← hq,
    rayGauss_eq hi hs he (smul_ne_zero (ne_of_gt hz) hn),radial_smul _ _ hz,radial_fixed hi hf,
    normal_eq_of_bundle ⟨_,hi⟩ ⟨s,Y,hs,he⟩ hp]

include hi hs he hk hc in
theorem rayGauss_frontier_smooth (hx : x ∈ frontier (K : Set (E n))) :
    ContDiffAt ℝ ∞ (rayGauss K) x := by
  let u := normal K x
  have ha : rayChart K u u.val = x :=
    (rayChart_center K u).trans
      (SmoothSummand.unique hk u x (mem_bundle_iff.mpr (normal_spec ⟨0,hi⟩ hx))).symm
  obtain ⟨D,hD⟩ := chart_invertible hi hk u
  have h₀ : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h := chart_smooth hc u
  have hd := h.hasStrictFDerivAt hD h₀
  let g := h.localInverse hD h₀
  have hg : ContDiffAt ℝ ∞ g (rayChart K u u.val) := h.to_localInverse hD h₀
  have hv : ContDiffAt ℝ ∞ NormedSpace.normalize u.val := by
    have hu := ne_zero_of_mem_unit_sphere u
    exact ((contDiffAt_id.norm ℝ hu).inv (norm_ne_zero_iff.mpr hu)).smul contDiffAt_id
  have hv' : ContDiffAt ℝ ∞ NormedSpace.normalize (g (rayChart K u u.val)) := by
    rwa [show g (rayChart K u u.val) = u.val from h.localInverse_apply_image hD h₀]
  rw [← ha]
  apply (hv'.comp _ hg).congr_of_eventuallyEq
  filter_upwards [hd.eventually_right_inverse,
    hd.localInverse_tendsto.eventually (rayChart_normal hi hs he hk u)] with y hy he'
  exact (congrArg (rayGauss K) hy.symm).trans he'

include hi hs he hk hc in
theorem smooth_rayGauss (hx : x ≠ 0) : ContDiffAt ℝ ∞ (rayGauss K) x := by
  let r := (gauge (K : Set (E n)) x)⁻¹
  have hr : 0 < r := inv_pos.mpr (radial_gauge_pos hi hx)
  have hf : ContDiffAt ℝ ∞ (rayGauss K) (r • x) :=
    rayGauss_frontier_smooth hi hs he hk hc (radial_mem_frontier hi hx)
  have hd : ContDiffAt ℝ ∞ (fun y : E n => r • y) x :=
    (contDiffAt_const (c := r)).smul contDiffAt_id
  apply (hf.comp x hd).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with y hy
  change rayGauss K y = rayGauss K (r • y)
  rw [rayGauss_eq hi hs he hy,rayGauss_eq hi hs he (smul_ne_zero hr.ne' hy),radial_smul K y hr]

end

end Dar.Boundary.Smoothing
