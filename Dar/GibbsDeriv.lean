module

public import Dar.GibbsAverage

@[expose] public section

/-!
# Derivatives of the mean and covariance

Translate the coordinates by a fixed center before differentiating.
At the chosen tilt the mean of the translated coordinates is zero.
Thus the derivative of their second moment coincides with that of
the covariance, and the third centered moment gives this derivative.
-/

open Module Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace Dar.Gibbs
open Competitor

variable {n : ℕ} [NeZero n] {F : E n → ℝ} {h c : ℝ}
    (hF : Continuous F) (hh : 0 < h) (hc : 0 < c)
    (hl : ∀ x, c * ‖x‖^2 ≤ F x)

include hF hh hc hl

theorem center_smooth : ContDiff ℝ ∞ (center F h) :=
  avg_smooth hF hh hc hl (Growth.id n)

theorem center_deriv (u η : E n) :
    fderiv ℝ (center F h) u η = h⁻¹ • covariance F h u η := by
  let a := center F h u
  have he : avg F h (fun x => x-a) = fun v => center F h v - a :=
    funext fun v => centered_integral hF hh hc hl v a
  have hd := avg_deriv hF hh hc hl (Growth.sub_const a) u η
  have hi := ((center_smooth hF hh hc hl).differentiable (by simp) u).hasFDerivAt.sub_const a
  rw [he,hi.fderiv] at hd
  rw [hd,covariance,ContinuousLinearMap.integral_apply (cov_integrable hF hh hc hl u _)]
  simp only [_root_.smul_apply,rankOne_apply,a]

theorem shifted_covariance (a u : E n) :
    avg F h (fun x => rankOne ℝ (x-a) (x-a)) u =
      covariance F h u + rankOne ℝ (center F h u - a) (center F h u - a) := by
  let b := center F h u
  let R : E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] E n := rankOne ℝ
  let p := prob F h u
  let L := R (b-a) + R.flip (b-a)
  have h₁ := cov_integrable hF hh hc hl u b
  have h₂ := prob_integrable_smul hF hh hc hl (Growth.sub_const b) u
  have h₃ := (prob_integrable hF hh hc hl u).smul_const (R (b-a) (b-a))
  have h₄ := L.integrable_comp h₂
  have hx : (fun x => p x • R (x-a) (x-a)) = fun x =>
      p x • R (x-b) (x-b) + L (p x • (x-b)) + p x • R (b-a) (b-a) := by
    funext x
    conv_lhs => rw [← sub_add_sub_cancel x b a]
    simp only [L,map_smul,map_add,_root_.add_apply,ContinuousLinearMap.flip_apply,smul_add]
    abel
  change (∫ x, p x • R (x-a) (x-a)) = _ + R (b-a) (b-a)
  have hsum : Integrable (fun x => p x • R (x-b) (x-b) + L (p x • (x-b))) := h₁.add h₄
  rw [hx,integral_add hsum h₃,integral_add h₁ h₄,
    L.integral_comp_comm h₂,integral_smul_const]
  rw [prob_integral hF hh hc hl,centered_integral hF hh hc hl,one_smul]
  unfold b
  rw [sub_self,map_zero,add_zero]
  rfl

omit [NeZero n] hF hh hc hl in
private theorem smooth_square {W T : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    (R : W →L[ℝ] W →L[ℝ] T) (g : W → W) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun v => R (g v) (g v)) :=
  (R.contDiff.comp hg).clm_apply hg

theorem covariance_smooth : ContDiff ℝ ∞ (covariance F h) := by
  have hi := center_smooth hF hh hc hl
  let R : E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] E n := rankOne ℝ
  have he : covariance F h = fun u =>
      avg F h (fun x => rankOne ℝ (x-0) (x-0)) u - R (center F h u) (center F h u) := by
    funext u
    rw [shifted_covariance hF hh hc hl 0 u,sub_zero]
    exact (add_sub_cancel_right _ _).symm
  rw [he]
  exact (avg_smooth hF hh hc hl ((Growth.sub_const 0).rank (Growth.sub_const 0))).sub
    (smooth_square (T := E n →L[ℝ] E n) R _ hi)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1400000 in
theorem covariance_deriv (u η x y : E n) :
    ⟪fderiv ℝ (covariance F h) u η x,y⟫ = h⁻¹ *
      ∫ z, prob F h u z * (⟪z-center F h u,η⟫ *
        (⟪z-center F h u,x⟫ * ⟪z-center F h u,y⟫)) := by
  let a := center F h u
  let R : E n →L[ℝ] E n →L[ℝ] E n →L[ℝ] E n := rankOne ℝ
  have hb := ((center_smooth hF hh hc hl).differentiable (by simp) u).hasFDerivAt.sub_const a
  have hx := (R.hasFDerivAt.comp u hb).clm_apply hb
  have hc' := ((covariance_smooth hF hh hc hl).differentiable (by simp) u).hasFDerivAt
  have hsum := hc'.fun_add hx
  have he : (fun v => covariance F h v + R (center F h v-a) (center F h v-a)) =
      avg F h (fun z => R (z-a) (z-a)) :=
    funext fun v => (shifted_covariance hF hh hc hl a v).symm
  change HasFDerivAt (fun v => covariance F h v + R (center F h v-a) (center F h v-a)) _ u at hsum
  rw [he] at hsum
  have hg := (Growth.sub_const a).rank (Growth.sub_const a)
  have hd := avg_deriv hF hh hc hl hg u η
  have hder : fderiv ℝ (avg F h (fun z => R (z-a) (z-a))) u = fderiv ℝ (covariance F h) u := by
    rw [hsum.fderiv]
    ext t : 1
    change _ + (R (center F h u-a) _ + R _ (center F h u-a)) = _
    rw [show center F h u-a = 0 from sub_self _,map_zero,_root_.zero_apply,map_zero,zero_add,add_zero]
    rfl
  rw [hder] at hd
  have hi := prob_integrable_smul hF hh hc hl (((Growth.sub_const a).linear η).smul hg) u
  have ht := (ContinuousLinearMap.apply ℝ (E n) x).integrable_comp hi
  rw [hd,_root_.smul_apply,real_inner_smul_left,ContinuousLinearMap.integral_apply hi x,
    real_inner_comm]
  refine congrArg (h⁻¹ * ·) ?_
  refine (integral_inner (𝕜 := ℝ) ht y).symm.trans (integral_congr_ae ?_)
  filter_upwards with z
  simp only [ContinuousLinearMap.apply_apply,_root_.smul_apply,rankOne_apply,
    real_inner_smul_right,real_inner_comm (z-a) y,a]

end Dar.Gibbs
