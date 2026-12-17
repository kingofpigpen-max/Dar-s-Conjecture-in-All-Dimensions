module

public import Dar.GibbsInclusion
public import Dar.GibbsNormalization
public import Dar.GibbsImage

@[expose] public section

/-!
# The central ellipsoid of a support section

A point in the smaller ellipsoid carries a full neighborhood with
controlled depth. A supporting plane then bounds the gradient in the
dual ellipsoid. The same estimate holds along the straight segment
from a minimum, with both depth and radius scaled by the parameter.
-/

open Module Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace
namespace Dar.Gibbs
open Competitor

variable {n : ℕ}

structure Potential (F : E n → ℝ) : Prop where
  convex : ConvexOn ℝ univ F
  diff : Differentiable ℝ F
  lip : ∃ L, LipschitzWith L (gradient F)
  growth : ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖^2 ≤ F x

noncomputable def axis (F : E n → ℝ) (h : ℝ) (u : E n) := root (covariance F h u)

noncomputable def excess (F : E n → ℝ) (h : ℝ) (u y x : E n) :=
  (F x-⟪u,x⟫-(F y-⟪u,y⟫))/h

def zone (F : E n → ℝ) (h : ℝ) (u : E n) : Set (E n) :=
  {x | ‖(axis F h u).inverse (x-center F h u)‖ ≤ innerSize n / 2}

def Patch (F : E n → ℝ) (h : ℝ) (u y x : E n) : Prop :=
  ∀ v : E n, ‖v‖ ≤ innerSize n / 4 → excess F h u y (x + axis F h u v) ≤ height n

variable {F : E n → ℝ} {h : ℝ} {x y u : E n}

theorem measurable_zone (F : E n → ℝ) (h : ℝ) (u : E n) : MeasurableSet (zone F h u) :=
  (isClosed_le (show Continuous (fun x => ‖(axis F h u).inverse (x-center F h u)‖)
    by fun_prop) continuous_const).measurableSet

theorem Patch.depth (hx : Patch F h u y x) : excess F h u y x ≤ height n := by
  simpa only [map_zero,add_zero] using
    hx 0 ((show ‖(0:E n)‖ ≤ 0 from norm_zero.le).trans (by have := innerSize_pos n; positivity))

theorem test_norm {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d)
    (he : ∀ v : E n, ‖v‖ ≤ r → ⟪x,v⟫ ≤ d) : ‖x‖ ≤ d/r := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [norm_zero]
    exact div_nonneg hd hr.le
  have hp := norm_pos_iff.mpr hx
  have hv := he ((r/‖x‖) • x) (by rw [norm_smul,Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ hp.ne'])
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,sq,← mul_assoc,div_mul_cancel₀ _ hp.ne',
    mul_comm] at hv
  exact (le_div_iff₀ hr).mpr hv

namespace Potential

variable (H : Potential F)
include H

theorem minimizes (y z : E n) :
    F y - ⟪gradient F y,y⟫ ≤ F z - ⟪gradient F y,z⟫ := by
  have ht := supporting H.convex H.diff y z
  rw [inner_sub_right] at ht
  linarith

theorem excess_diff (h : ℝ) (u y : E n) :
    Differentiable ℝ (excess F h u y) := by
  unfold excess
  simp only [div_eq_mul_inv]
  have hi : Differentiable ℝ (fun x : E n => ⟪u,x⟫) := (innerSL ℝ u).differentiable
  exact ((H.diff.sub hi).sub_const _).mul_const _

variable [NeZero n] (hh : 0 < h)
include hh

theorem normalized (hu : ∀ z, F y-⟪u,y⟫ ≤ F z-⟪u,z⟫) :
    Depth (prob F h u) (excess F h u y) (center F h u) y (axis F h u) := by
  obtain ⟨c,hc,hl⟩ := H.growth
  exact depth H.diff.continuous hh hc hl H.convex u y hu

theorem axis_pos (u : E n) : (axis F h u).IsPositive := by
  obtain ⟨c,hc,hl⟩ := H.growth
  exact root_pos (covariance_pos H.diff.continuous hh hc hl u)

theorem axis_inv (u : E n) : (axis F h u).IsInvertible := by
  obtain ⟨c,hc,hl⟩ := H.growth
  exact root_invertible (covariance_pos H.diff.continuous hh hc hl u)
    (covariance_invertible H.diff.continuous hh hc hl u)

theorem zone_excess (hu : ∀ z, F y-⟪u,y⟫ ≤ F z-⟪u,z⟫) (hx : x ∈ zone F h u)
    (v : E n) (hv : ‖v‖ ≤ innerSize n / 2) :
    excess F h u y (x + axis F h u v) ≤ height n := by
  apply (H.normalized hh hu).inner_bound (H.excess_diff _ _ _)
  rw [add_sub_right_comm,map_add,(H.axis_inv hh u).inverse_apply_eq.mpr rfl]
  exact (norm_add_le _ _).trans ((add_le_add hx hv).trans_eq (add_halves _))

theorem zone_patch (hu : ∀ z, F y-⟪u,y⟫ ≤ F z-⟪u,z⟫) (hx : x ∈ zone F h u) :
    Patch F h u y x := by
  intro v hv
  exact H.zone_excess hh hu hx v (hv.trans (by linarith [innerSize_pos n]))

theorem segment_excess (hu : ∀ z, F y-⟪u,y⟫ ≤ F z-⟪u,z⟫) (hx : x ∈ zone F h u)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (v : E n) (hv : ‖v‖ ≤ s * (innerSize n / 2)) :
    excess F h u y ((1-s) • y+s • x + axis F h u v) ≤ s * height n := by
  have hv' : ‖s⁻¹ • v‖ ≤ innerSize n / 2 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hs]
    exact hv
  have he := H.zone_excess hh hu hx _ hv'
  have hD := H.normalized hh hu
  rw [show (1-s) • y+s • x + axis F h u v =
    (1-s) • y+s • (x+axis F h u (s⁻¹ • v)) by
      rw [smul_add,map_smul,smul_inv_smul₀ hs.ne',add_assoc]]
  refine (hD.convex.2 (mem_univ _) (mem_univ _) (sub_nonneg.mpr hs') hs.le
    (by ring)).trans ?_
  rw [hD.zero,smul_zero,zero_add,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left he hs.le

theorem segment_patch (hu : ∀ z, F y-⟪u,y⟫ ≤ F z-⟪u,z⟫) (hx : x ∈ zone F h u)
    {s : ℝ} (hs : 1/2 ≤ s) (hs' : s ≤ 1) :
    Patch F h u y ((1-s) • y+s • x) := by
  intro v hv
  refine (H.segment_excess hh hu hx (by linarith : 0 < s) hs' v ?_).trans
    (mul_le_of_le_one_left (height_pos n).le hs')
  nlinarith [innerSize_pos n]

theorem patch_gradient (hu : ∀ z, F y-⟪u,y⟫ ≤ F z-⟪u,z⟫)
    {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d)
    (he : ∀ v : E n, ‖v‖ ≤ r → excess F h u y (x+axis F h u v) ≤ d) :
    ‖axis F h u (gradient F x-u)‖ ≤ (d/r)*h := by
  rw [div_mul_eq_mul_div]
  apply test_norm hr (mul_nonneg hd hh.le)
  intro v hv
  have hv' := (div_le_iff₀ hh).mp (he v hv)
  have hs := supporting H.convex H.diff x (x+axis F h u v)
  rw [add_sub_cancel_left] at hs
  rw [(H.axis_pos hh u).inner_left_eq_inner_right,inner_sub_left]
  rw [inner_add_right] at hv'
  linarith [hu x]

theorem zone_gradient (hu : ∀ z, F y-⟪u,y⟫ ≤ F z-⟪u,z⟫) (hx : x ∈ zone F h u) :
    ‖axis F h u (gradient F x-u)‖ ≤ height n / (innerSize n / 4) * h :=
  H.patch_gradient hh hu (by have := innerSize_pos n; positivity) (height_pos n).le
    (H.zone_patch hh hu hx)

end Potential
end Dar.Gibbs
