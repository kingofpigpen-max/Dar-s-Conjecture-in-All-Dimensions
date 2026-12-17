module

public import Dar.GraphDerivative
public import Dar.GraphFits

@[expose] public section

/-!
# The slope as a function of the ambient normal
-/

open Set ConvexBody Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal
namespace Dar.Boundary.Chart.Frame
open Competitor ContinuousLinearMap

variable {n j : ℕ} {F : Frame n j} {u : U n} {K Y : ConvexBody (E n)}
  {s : ℝ} {t : F.Vᗮ} {y : E j}

noncomputable def aslope (F : Frame n j) (z : E n) :=
  ⟪F.axis.val,z⟫⁻¹ • project F.vertical (F.part z)

theorem aslope_eq (h : F.part u.val ≠ 0) : F.aslope u.val = slope F.vertical (F.direction u) := by
  rw [aslope,real_inner_comm,F.axis_inner,← congrArg (project F.vertical) (F.recover u),map_smul,smul_smul,mul_inv_rev,
    mul_assoc,inv_mul_cancel₀ (norm_pos_iff.mpr h).ne',mul_one]
  rfl

theorem aslope_contDiffAt (hp : 0 < ⟪u.val,F.axis.val⟫) : ContDiffAt ℝ 1 F.aslope u.val := by
  unfold aslope
  have h : ⟪F.axis.val,u.val⟫ ≠ 0 := by rw [real_inner_comm]; exact hp.ne'
  exact ((innerSL ℝ F.axis.val).contDiff.contDiffAt.inv h).smul
    (((project F.vertical).comp F.part).contDiff.contDiffAt)

theorem incline_lift (hp : 0 < ⟪u.val,F.axis.val⟫) (x : base F.vertical) :
    F.tangentLift u (incline F.vertical (F.direction u) x) =
      F.lift (incline F.vertical (F.direction u) x) := by
  rw [tangentLift,comp_apply,unitProj_fixed (incline_orthogonal (F.direction_pos hp).2 x)]
  rfl

theorem aslope_deriv (hp : 0 < ⟪u.val,F.axis.val⟫) :
    HasFDerivAt F.aslope
      (⟪u.val,F.axis.val⟫⁻¹ • (F.tangentLift u |>.comp
        (incline F.vertical (F.direction u))).adjoint) u.val := by
  have hd := ((aslope_contDiffAt hp).differentiableAt (by norm_num)).hasFDerivAt
  let L := (project F.vertical).comp F.part
  have he := ((innerSL ℝ F.axis.val).hasFDerivAt.smul hd)
  have heq : L =ᶠ[𝓝 u.val] (fun z => ⟪F.axis.val,z⟫ • F.aslope z) := by
    have ha : 0 < ⟪F.axis.val,u.val⟫ := by rwa [real_inner_comm]
    filter_upwards [((innerSL ℝ F.axis.val).continuous.continuousAt (x := u.val)).eventually
      (lt_mem_nhds ha)] with z hz
    exact (smul_inv_smul₀ (show ⟪F.axis.val,z⟫ ≠ 0 from ne_of_gt hz) _).symm
  have h := (he.congr_of_eventuallyEq heq).unique L.hasFDerivAt
  convert hd using 1
  apply ContinuousLinearMap.ext
  intro a
  apply ext_inner_right ℝ
  intro x
  have hx := congrArg (fun B : E n →L[ℝ] base F.vertical => ⟪B a,x⟫) h
  simp only [L,add_apply,smul_apply,smulRight_apply,innerSL_apply_apply,inner_add_left,
    real_inner_smul_left,comp_apply,project_inner,F.part_inner,
    aslope_eq (F.direction_pos hp).1,slope_inner] at hx
  rw [smul_apply,real_inner_smul_left,adjoint_inner_left,comp_apply,incline_lift hp,
    incline_apply,map_sub,map_smul,inner_sub_right,real_inner_smul_right,← div_eq_inv_mul,div_eq_iff hp.ne']
  rw [real_inner_comm u.val F.axis.val,real_inner_comm a F.axis.val] at hx
  change _ - _ * ⟪a,F.axis.val⟫ = _
  linarith only [hx]

theorem aslope_deriv_congr (_hp : 0 < ⟪u.val,F.axis.val⟫) (W : E n →L[ℝ] E n) :
    (⟪u.val,F.axis.val⟫⁻¹ • (F.tangentLift u |>.comp
        (incline F.vertical (F.direction u))).adjoint).comp
      (W.comp ((F.tangentLift u).comp (incline F.vertical (F.direction u)))) =
    congruence F.vertical (F.direction u) (F.sectionShape u W) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro z
  rw [comp_apply,smul_apply,real_inner_smul_left,adjoint_inner_left,
    congruence_inner,sectionShape_inner,F.axis_inner,mul_inv_rev,mul_assoc]
  rfl

variable [NeZero j]

theorem Active.slope_eq (h : F.Active K t) (hs : 0 < s) (he : K = Y+s • unitBall n)
    (hy : y ∈ _root_.frontier (↑(F.body K t) : Set (E j))) (N : E n → E n)
    (hN : ∀ v : U n, (v,F.point t y) ∈ _root_.Dar.Boundary.bundle K → N (F.point t y) = v.val) :
    slope F.vertical (normal (F.body K t) y) = F.aslope (N (F.point t y)) := by
  obtain ⟨d,hd⟩ := K.exists_isOuterNormal h.full (h.frontier hy)
  let v : U n := ⟨d,mem_sphere_zero_iff_norm.mpr hd.norm_eq_one⟩
  have hv : (v,F.point t y) ∈ _root_.Dar.Boundary.bundle K := mem_bundle_iff.mpr hd
  rw [hN v hv,aslope_eq (h.ne_zero hv),h.unique hs he hv
    (mem_bundle_iff.mpr (normal_spec h.body_full hy))]

end Dar.Boundary.Chart.Frame
