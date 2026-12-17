module

public import Dar.GibbsSegmentIntegral

@[expose] public section

/-!
# A change of variables by the center of the averaging measure

The map takes a point to its sum with the center at its gradient.
It is injective and maps each fixed compact set into a bounded set,
uniformly as the scale decreases. Its Jacobian is exactly the weight
in the ambient estimate.
-/

open Module Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace ENNReal

namespace Dar.Gibbs
open Competitor

variable {n : ℕ} {F : E n → ℝ} {A : E n →L[ℝ] E n} {h C : ℝ} {S : Set (E n)}

noncomputable def centerMap (F : E n → ℝ) (h : ℝ) (y : E n) :=
  y + center F h (gradient F y)

noncomputable def centerJac (F : E n → ℝ) (h : ℝ) (y : E n) :=
  ContinuousLinearMap.id ℝ (E n) +
    (fderiv ℝ (center F h) (gradient F y)).comp (fderiv ℝ (gradient F) y)

namespace Potential

variable [NeZero n] (H : Potential F)
include H

theorem centerMap_bound (R : ℝ) :
    ∃ M : ℝ, ∀ h ∈ Ioc (0:ℝ) 1, MapsTo (centerMap F h) (closedBall 0 R) (closedBall 0 M) := by
  obtain ⟨c,hc,hl⟩ := H.growth
  have hk := isCompact_closedBall (0:E n) R
  have hg := H.lip.choose_spec.continuous
  obtain ⟨N,hN⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn
    (H.diff.continuous.sub (hg.inner (𝕜:=ℝ) continuous_id)).continuousOn
  let b := (|D| + height n + |N|)/c
  refine ⟨R + max 1 b,fun h hh y hy => ?_⟩
  let u := gradient F y
  let x := center F h u
  have hz : x ∈ zone F h u := by
    simpa only [T,map_zero,add_zero] using
      H.T_in_zone hh.1 u ((norm_zero (E:=E n)).le.trans (smallRadius_pos n).le)
  have he := (H.zone_patch hh.1 (H.minimizes y) hz).depth
  unfold excess at he
  have h₀ := (div_le_iff₀ hh.1).mp he
  have h₁ : F y - ⟪u,y⟫ ≤ |D| :=
    (Real.le_norm_self _).trans ((hD _ hy).trans (le_abs_self _))
  have h₂ : ⟪u,x⟫ ≤ |N| * ‖x‖ := (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((hN _ hy).trans (le_abs_self _)) (norm_nonneg _))
  have h₃ : c * ‖x‖^2 ≤ |D| + height n + |N| * ‖x‖ := by
    linarith only [h₀,h₁,h₂,hl x,mul_le_of_le_one_right (height_pos n).le hh.2]
  rw [mem_closedBall,dist_zero_right] at hy ⊢
  apply (norm_add_le _ _).trans
  apply add_le_add hy
  by_cases hx : ‖x‖ ≤ 1
  · exact hx.trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  change ‖x‖ ≤ (|D| + height n + |N|)/c
  apply (le_div_iff₀ hc).mpr
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans (not_le.mp hx))
  nlinarith only [h₃, mul_le_mul_of_nonneg_left (not_le.mp hx).le
    (add_nonneg (abs_nonneg D) (height_pos n).le)]

variable (hh : 0 < h)
include hh

theorem centerMap_injective : Function.Injective (centerMap F h) := by
  have hz : ‖(0:E n)‖ ≤ smallRadius n := by rw [norm_zero]; exact (smallRadius_pos n).le
  have h₁ : ∀ u v, u ≠ v → 0 < ⟪center F h u-center F h v,u-v⟫ := by
    simpa only [T,map_zero,add_zero] using H.strict_T hh hz
  have hi := interpolate_injective H.convex H.diff h₁ (s:=1/2) (by constructor <;> norm_num)
  intro x y he
  apply hi
  unfold interpolate
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num,← smul_add,← smul_add]
  exact congrArg ((1/2:ℝ) • ·) he

theorem centerMap_deriv {y : E n} (hd : DifferentiableAt ℝ (gradient F) y) :
    HasFDerivAt (centerMap F h) (centerJac F h y) y :=
  (hasFDerivAt_id y (𝕜:=ℝ)).add
    ((((H.smooth_center hh).differentiable (by simp)) _).hasFDerivAt.comp y hd.hasFDerivAt)

theorem centerJac_det (y : E n) :
    (centerJac F h y).det = factor (axis F h (gradient F y)) (fderiv ℝ (gradient F) y) h := by
  let A := axis F h (gradient F y)
  let S := fderiv ℝ (gradient F) y
  obtain ⟨c,hc,hl⟩ := H.growth
  have he : (centerJac F h y).toLinearMap =
      1 + h⁻¹ • (A.toLinearMap ∘ₗ (A.toLinearMap ∘ₗ S.toLinearMap)) := by
    have hr : A.comp A = covariance F h (gradient F y) :=
      root_sq (covariance_pos H.diff.continuous hh hc hl _)
    ext x : 1
    change x + fderiv ℝ (center F h) (gradient F y) (S x) = x + h⁻¹ • A (A (S x))
    rw [center_deriv H.diff.continuous hh hc hl,← hr]
    rfl
  change LinearMap.det (centerJac F h y).toLinearMap = _
  rw [he,Wedge.cyclic_det,LinearMap.comp_assoc]
  rfl

end Potential
end Dar.Gibbs
