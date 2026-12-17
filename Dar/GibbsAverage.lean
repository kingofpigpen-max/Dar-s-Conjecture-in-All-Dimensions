module

public import Dar.GibbsCovariance

@[expose] public section

/-!
# The first derivative of a normalized moment

Differentiate the identity between the unnormalized moment and the
product of the average and the partition function. The derivative of
the partition function subtracts the mean of the inserted factor.
-/

open Module Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace Dar.Gibbs
open Competitor

variable {n : ℕ} {F : E n → ℝ} {h c : ℝ}
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E n → G}

theorem Growth.linear {g : E n → E n} (hg : Growth g) (v : E n) :
    Growth (fun x => ⟪g x,v⟫) := by
  obtain ⟨hg,m,C,hC,hg'⟩ := hg
  refine ⟨hg.inner continuous_const,m,C*‖v‖,by positivity,fun x => ?_⟩
  rw [mul_right_comm]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hg' x) (norm_nonneg _))

theorem Growth.smul {g : E n → ℝ} (hg : Growth g) (hf : Growth f) :
    Growth (fun x => g x • f x) := by
  obtain ⟨hg,m,C,hC,hg'⟩ := hg
  obtain ⟨hf,l,D,hD,hf'⟩ := hf
  refine ⟨hg.smul hf,m+l,C*D,by positivity,fun x => ?_⟩
  rw [norm_smul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (hg' x) (hf' x) (norm_nonneg _) (by positivity)

variable [NeZero n] (hF : Continuous F) (hh : 0 < h) (hc : 0 < c)
    (hl : ∀ x, c * ‖x‖^2 ≤ F x)

include hF hh hc hl

theorem avg_deriv (hf : Growth f) (u η : E n) :
    fderiv ℝ (avg F h f) u η =
      h⁻¹ • ∫ x, prob F h u x • (⟪x-center F h u,η⟫ • f x) := by
  let Z := fun u => ∫ x, mass F h u x
  have hz : Z u ≠ 0 := (mass_integral_pos hF hh hc hl u).ne'
  have he : Z = moment F h (fun _ => (1:ℝ)) := by
    funext v
    simp [Z,moment]
  have hd : HasFDerivAt Z (moment F h (insertLinear h (fun _ => (1:ℝ))) u) u :=
    he.symm ▸ moment_deriv hF hh hc hl (Growth.const (1:ℝ)) u
  have ha := (avg_smooth hF hh hc hl hf).differentiable (by simp) u
  have hM := hd.fun_smul ha.hasFDerivAt
  have heq : (fun v => Z v • avg F h f v) = moment F h f := by
    ext v : 1
    rw [avg_eq,smul_inv_smul₀ (show Z v ≠ 0 from (mass_integral_pos hF hh hc hl v).ne')]
  rw [heq] at hM
  have hi := DFunLike.congr_fun (hM.unique (moment_deriv hF hh hc hl hf u)) η
  rw [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply] at hi
  have hin (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T] (g : E n → T) (hg : Growth g) :
      (moment F h (insertLinear h g) u) η =
        Z u • (h⁻¹ • ∫ x, prob F h u x • (⟪x,η⟫ • g x)) := by
    rw [moment,ContinuousLinearMap.integral_apply
      (mass_integrable_smul hF hh hc hl (hg.insert h) u),←integral_smul,←integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    rw [prob,mul_smul]
    change (mass F h u x • insertLinear h g x) η =
      Z u • h⁻¹ • (Z u)⁻¹ • mass F h u x • ⟪x,η⟫ • g x
    rw [insertLinear,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,
      _root_.smul_apply,innerSL_apply_apply,smul_comm (h⁻¹) ((Z u)⁻¹),
      smul_inv_smul₀ hz,smul_comm (h⁻¹) (mass F h u x),smul_assoc]
  rw [hin _ _ (Growth.const (1:ℝ)),hin _ _ hf] at hi
  have hw : (∫ x, prob F h u x • (⟪x,η⟫ • (1:ℝ))) = ⟪center F h u,η⟫ := by
    rw [center,real_inner_comm,← integral_inner (prob_integrable_smul hF hh hc hl (Growth.id n) u)]
    simp only [smul_eq_mul,mul_one,real_inner_smul_right,real_inner_comm η]
  rw [hw,smul_assoc,←smul_add] at hi
  have hi' := (smul_right_injective G hz) hi
  have ht := prob_integrable_smul hF hh hc hl (((Growth.id n).linear η).smul hf) u
  have ht' : Integrable (fun x => ⟪center F h u,η⟫ • prob F h u x • f x) :=
    (prob_integrable_smul hF hh hc hl hf u).smul ⟪center F h u,η⟫
  simp only [inner_sub_left,sub_smul,smul_sub]
  simp_rw [smul_comm (prob F h u _) ⟪center F h u,η⟫]
  rw [integral_sub ht ht',integral_smul,smul_sub]
  rw [←hi',smul_assoc,avg,add_sub_cancel_right]

end Dar.Gibbs
