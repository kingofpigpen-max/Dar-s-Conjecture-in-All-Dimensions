module

public import Dar.SummandChange
public import PaperLib.Geometry.Convex.MixedVolume.SmoothSupport
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

/-!
# Smooth supporting points and their radii of curvature

The gradient of a smooth support function selects the unique point of
each supporting face. Its differential is a positive symmetric operator
with range in the tangent hyperplane of the sphere.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal
namespace Dar.Boundary.SmoothSummand
open Competitor

variable {n : ℕ} {B : ConvexBody (E n)} {x : E n}

noncomputable def point (B : ConvexBody (E n)) : E n → E n := gradient B.innerSupportFun

noncomputable def radius (B : ConvexBody (E n)) : E n → E n →L[ℝ] E n :=
  fderiv ℝ (point B)

private theorem hom (B : ConvexBody (E n)) (x : E n) (c : ℝ) (hc : 0 ≤ c) :
    B.innerSupportFun (c • x) = c * B.innerSupportFun x := B.innerSupportFun_smul_of_nonneg x hc

theorem supporting (hb : B.IsC2Plus) (u : U n) : (u,point B u.val) ∈ bundle B := by
  have hc := (isC2Plus_iff.mp hb).1
  have hu := ne_zero_of_mem_unit_sphere u
  refine ⟨?_,inner_gradient_self_eq hc (hom B) hu⟩
  change point B u.val ∈ (B : Set (E n))
  rw [B.coe_eq_halfspaces]
  exact inner_gradient_le_of_subadd hc (hom B) B.innerSupportFun_add_le hu

theorem unique (hb : B.IsC2Plus) (u : U n) (y : E n) (hy : (u,y) ∈ bundle B) :
    y = point B u.val := by
  have hd := ((isC2Plus_iff.mp hb).1.contDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds (ne_zero_of_mem_unit_sphere u))).differentiableAt
      (by norm_num)
  have hm : IsLocalMin (fun z => B.innerSupportFun z - ⟪y,z⟫) u.val := by
    have he : ⟪y,u.val⟫ = B.innerSupportFun u.val := hy.2
    exact Eventually.of_forall fun v => by
      dsimp only
      rw [he,sub_self]
      exact sub_nonneg.mpr (B.inner_le_innerSupportFun v hy.1)
  have hd' : HasFDerivAt (fun z => B.innerSupportFun z - ⟪y,z⟫)
      (fderiv ℝ B.innerSupportFun u.val - innerSL ℝ y) u.val :=
    hd.hasFDerivAt.fun_sub (innerSL ℝ y).hasFDerivAt
  have hz := hd'.fderiv.symm.trans hm.fderiv_eq_zero
  have h : HasGradientAt B.innerSupportFun y u.val := by
    apply hasGradientAt_iff_hasFDerivAt.mpr
    rw [show InnerProductSpace.toDual ℝ (E n) y = fderiv ℝ B.innerSupportFun u.val from
      (sub_eq_zero.mp hz).symm]
    exact hd.hasFDerivAt
  exact h.gradient.symm

theorem point_smooth (hb : B.IsC2Plus) (u : U n) : ContDiffAt ℝ 1 (point B) u.val := by
  have hd := (isC2Plus_iff.mp hb).1.contDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds (ne_zero_of_mem_unit_sphere u))
  have hf : ContDiffAt ℝ 1 (fderiv ℝ B.innerSupportFun) u.val :=
    hd.fderiv_right (by norm_num)
  let T : (E n →L[ℝ] ℝ) →L[ℝ] E n :=
    (InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact T.contDiff.contDiffAt.comp _ hf

theorem point_lipschitz (hb : B.IsC2Plus) :
    ∃ c, LipschitzOnWith c (point B) (U n) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_sphere _ _)
  intro u hu
  obtain ⟨c,S,hs,hc⟩ := (point_smooth hb ⟨u,hu⟩).exists_lipschitzOnWith
  exact ⟨c,S,mem_nhdsWithin_of_mem_nhds hs,hc⟩

theorem point_deriv (hb : B.IsC2Plus) (u : U n) :
    HasFDerivAt (point B) (radius B u.val) u.val :=
  ((point_smooth hb u).differentiableAt one_ne_zero).hasFDerivAt

theorem radius_continuousAt (hb : B.IsC2Plus) (u : U n) : ContinuousAt (radius B) u.val :=
  ((point_smooth hb u).fderiv_right (m := 0) (by simp)).continuousAt

theorem radius_positive (hb : B.IsC2Plus) (u : U n) : (radius B u.val).IsPositive := by
  have hc := (isC2Plus_iff.mp hb).1
  have hu := ne_zero_of_mem_unit_sphere u
  exact (ContinuousLinearMap.isPositive_iff _).mpr
    ⟨inner_fderiv_gradient_symm hc hu,
      inner_fderiv_gradient_nonneg_of_subadd hc (hom B) B.innerSupportFun_add_le hu⟩

theorem radius_tangent (hb : B.IsC2Plus) (u : U n) (v : E n) :
    ⟪u.val,radius B u.val v⟫ = 0 := by
  have hc := (isC2Plus_iff.mp hb).1
  have hu := ne_zero_of_mem_unit_sphere u
  rw [radius,point,←inner_fderiv_gradient_symm hc hu,fderiv_gradient_self hc (hom B) hu,
    inner_zero_left]

end Dar.Boundary.SmoothSummand
