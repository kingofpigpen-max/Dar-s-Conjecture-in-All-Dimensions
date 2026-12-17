module

public import Dar.GibbsBasics

@[expose] public section

/-!
# Differentiation of the tilted moments

A derivative inserts one linear factor in the integral. Applying the
same argument to operator-valued moments proves smoothness to all
orders. Normalizing the integral centers the inserted factor.
-/

open Module Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace Dar.Gibbs
open Competitor

noncomputable section

variable {n : ℕ} {F : E n → ℝ} {h c : ℝ}
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E n → G}

def moment (F : E n → ℝ) (h : ℝ) (f : E n → G) (u : E n) :=
  ∫ x, mass F h u x • f x

def avg (F : E n → ℝ) (h : ℝ) (f : E n → G) (u : E n) :=
  ∫ x, prob F h u x • f x

def insertLinear (h : ℝ) (f : E n → G) (x : E n) : E n →L[ℝ] G :=
  (h⁻¹ • innerSL ℝ x).smulRight (f x)

theorem Growth.insert (hf : Growth f) (h : ℝ) : Growth (insertLinear h f) := by
  obtain ⟨hf,m,C,hC,hf'⟩ := hf
  refine ⟨?_,m+1,‖h⁻¹‖ * C,by positivity,fun x => ?_⟩
  · have he : Continuous (fun x : E n => h⁻¹ • innerSL ℝ x) :=
      (continuous_const (y := h⁻¹)).smul (innerSL ℝ).continuous
    exact ((ContinuousLinearMap.smulRightL ℝ (E n) G).continuous.comp he).clm_apply hf
  · have he : ‖innerSL ℝ x‖ = ‖x‖ := (toDual ℝ (E n)).norm_map x
    rw [insertLinear,ContinuousLinearMap.norm_smulRight_apply,norm_smul,he,pow_succ]
    refine (mul_le_mul_of_nonneg_left (hf' x) (by positivity : 0 ≤ ‖h⁻¹‖ * ‖x‖)).trans ?_
    rw [show ‖h⁻¹‖ * ‖x‖ * (C * (1 + ‖x‖) ^ m) =
      ‖h⁻¹‖ * C * ((1 + ‖x‖)^m * ‖x‖) by ring]
    gcongr
    exact le_add_of_nonneg_left zero_le_one

private theorem insert_deriv (F : E n → ℝ) (h : ℝ) (f : E n → G) (u x : E n) :
    HasFDerivAt (fun v => mass F h v x • f x) (mass F h u x • insertLinear h f x) u := by
  have hi : HasFDerivAt (fun v => ⟪v,x⟫) (innerSL ℝ x) u := by
    rw [show (fun v => ⟪v,x⟫) = innerSL ℝ x from funext fun v => real_inner_comm x v]
    exact (innerSL ℝ x).hasFDerivAt
  have ht := (((hi.sub_const (F x)).mul_const h⁻¹).exp).smul_const (f x)
  simp only [mass,div_eq_mul_inv]
  convert ht using 1
  ext v : 1
  simp [insertLinear,smul_smul,mul_assoc]

variable [NeZero n]

theorem moment_deriv (hF : Continuous F) (hh : 0 < h) (hc : 0 < c)
    (hl : ∀ x, c * ‖x‖^2 ≤ F x) (hf : Growth f) (u : E n) :
    HasFDerivAt (moment F h f) (moment F h (insertLinear h f) u) u := by
  obtain ⟨b,hb,hb'⟩ := growth_bound hh hc hl (hf.insert h) (‖u‖+1)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun v x => mass F h v x • f x)
    (F' := fun v x => mass F h v x • insertLinear h f x)
    (ball_mem_nhds u zero_lt_one)
    (Eventually.of_forall fun v => (mass_integrable_smul hF hh hc hl hf v).aestronglyMeasurable)
    (mass_integrable_smul hF hh hc hl hf u)
    (mass_integrable_smul hF hh hc hl (hf.insert h) u).aestronglyMeasurable
    (Eventually.of_forall fun x v hv => hb' v
      (by have ht := dist_triangle v u 0
          rw [dist_zero_right,dist_zero_right] at ht
          linarith [mem_ball.mp hv]) x)
    hb (Eventually.of_forall fun x v _ => insert_deriv F h f v x)

theorem moment_smooth (hF : Continuous F) (hh : 0 < h) (hc : 0 < c)
    (hl : ∀ x, c * ‖x‖^2 ≤ F x) (hf : Growth f) :
    ContDiff ℝ ∞ (moment F h f) := by
  apply contDiff_infty.mpr
  intro k
  induction k generalizing G with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (show Differentiable ℝ (moment F h f) from
      fun u => (moment_deriv hF hh hc hl hf u).differentiableAt).continuous
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun u => (moment_deriv hF hh hc hl hf u).differentiableAt,
      by simp,?_⟩
    rw [show fderiv ℝ (moment F h f) = moment F h (insertLinear h f)
      from funext fun u => (moment_deriv hF hh hc hl hf u).fderiv]
    exact ih (hf.insert h)

omit [NeZero n] in
theorem avg_eq (F : E n → ℝ) (h : ℝ) (f : E n → G) (u : E n) :
    avg F h f u = (∫ x, mass F h u x)⁻¹ • moment F h f u := by
  simp only [avg,prob,moment,mul_smul,integral_smul]

theorem avg_smooth (hF : Continuous F) (hh : 0 < h) (hc : 0 < c)
    (hl : ∀ x, c * ‖x‖^2 ≤ F x) (hf : Growth f) :
    ContDiff ℝ ∞ (avg F h f) := by
  have hz : ContDiff ℝ ∞ (fun u => ∫ x, mass F h u x) := by
    have he : (fun u => ∫ x, mass F h u x) = moment F h (fun _ => (1:ℝ)) := by
      funext u
      simp [moment]
    rw [he]
    exact moment_smooth hF hh hc hl (Growth.const (1:ℝ))
  rw [show avg F h f = _ from funext (avg_eq F h f)]
  exact (hz.inv (fun u => (mass_integral_pos hF hh hc hl u).ne')).smul
    (moment_smooth hF hh hc hl hf)

end

end Dar.Gibbs
