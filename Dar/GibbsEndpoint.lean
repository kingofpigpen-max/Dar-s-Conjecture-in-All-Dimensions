module

public import Dar.GibbsPointwise
public import Dar.GibbsFubini
public import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

@[expose] public section

/-!
# The square of an averaged pullback

Cauchy--Schwarz in the perturbation vector separates the energy from
the moving target determinant. Its average is bounded at each base
point, while the source determinant is retained for the reverse
change of variables.
-/

open Set Metric Module exteriorPower MeasureTheory TauCeti Filter
open scoped RealInnerProductSpace

namespace Dar.Gibbs
open Competitor

noncomputable section

theorem integral_product_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b c : X → ℝ} (hb : Integrable b μ) (hc : Integrable c μ)
    (hb' : ∀ᵐ x ∂μ, 0 ≤ b x) (hc' : ∀ᵐ x ∂μ, 0 ≤ c x)
    (h : ∀ᵐ x ∂μ, (a x)^2 ≤ b x * c x) :
    (∫ x, a x ∂μ)^2 ≤ (∫ x, b x ∂μ) * ∫ x, c x ∂μ := by
  have hB : (fun x => (Real.sqrt (b x))^2) =ᵐ[μ] b := hb'.mono fun x hx => Real.sq_sqrt hx
  have hC : (fun x => (Real.sqrt (c x))^2) =ᵐ[μ] c := hc'.mono fun x hx => Real.sq_sqrt hx
  have hi : MemLp (fun x => Real.sqrt (b x)) 2 μ :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      hb.aestronglyMeasurable)).mpr (hb.congr hB.symm)
  have hj : MemLp (fun x => Real.sqrt (c x)) 2 μ :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      hc.aestronglyMeasurable)).mpr (hc.congr hC.symm)
  have hl : ∀ᵐ x ∂μ, ‖a x‖ ≤ Real.sqrt (b x) * Real.sqrt (c x) := by
    filter_upwards [h,hB,hC] with x hx hb₀ hc₀
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.norm_eq_abs,sq_abs,mul_pow,hb₀,hc₀]
    exact hx
  rw [← sq_abs,← Real.norm_eq_abs]
  refine ((pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_of_norm_le
    (hi.integrable_mul hj) hl) 2).trans
      (sq_integral_mul_le_integral_sq_mul_integral_sq hi hj)).trans_eq ?_
  rw [integral_congr_ae hB,integral_congr_ae hC]

variable {n k : ℕ} {F : E n → ℝ} {h s : ℝ} {z y : E n}
  {α : E n → E n [⋀^Fin k]→L[ℝ] ℝ} {g : E n → ℝ}

/-- Density governing the squared norm of the averaged endpoint. -/
def allowance (F : E n → ℝ) (h : ℝ) (g : E n → ℝ) (k : ℕ) (y : E n) :=
  (2^(2*k) * windowBound n) * (charge F h y *
    ∫ z in closedBall 0 (smallRadius n), g (flow F h z y))

namespace Potential

variable [NeZero n] (H : Potential F) (hh : 0 < h)
include H hh

theorem ae_mix (hs : 0 < s) (y : E n) {p : E n → Prop} (hp : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ z ∂volume.restrict (closedBall 0 (smallRadius n)), p (mix F h s y z) := by
  let f := {x | ¬ p x}.indicator (fun _ => (1:ℝ))
  have he : f =ᵐ[volume] 0 := hp.mono fun x hx => indicator_of_notMem
    (show x ∉ {x | ¬p x} by simpa) _
  have hi : Integrable f := (integrable_zero _ _ _).congr he.symm
  obtain ⟨hi',he'⟩ := H.mix_change hh hs y hi.integrableOn
  rw [integral_congr_ae (ae_restrict_of_ae he),show (∫ a in window F h s y, (0 : E n → ℝ) a) = 0 from integral_zero _ _,mul_zero] at he'
  have he₀ := (integral_eq_zero_iff_of_nonneg (f := fun z => f (mix F h s y z))
    (fun _ => indicator_nonneg (fun _ _ => zero_le_one) _) hi').mp he'
  filter_upwards [he₀] with z hz
  by_contra hd
  change f (mix F h s y z) = 0 at hz
  rw [show f _ = 1 from indicator_of_mem hd _] at hz
  exact one_ne_zero hz

theorem ae_flow (y : E n) {p : E n → Prop} (hp : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ z ∂volume.restrict (closedBall 0 (smallRadius n)), p (flow F h z y) := by
  simpa only [mix_one,flow,Function.comp_apply] using H.ae_mix hh zero_lt_one y hp

theorem allowance_nonneg (k : ℕ) (hgp : ∀ x, 0 ≤ g x) (y : E n) :
    0 ≤ allowance F h g k y :=
  mul_nonneg (mul_nonneg (by positivity) (windowBound_nonneg n))
    (mul_nonneg (H.charge_nonneg hh y) (integral_nonneg fun _ => hgp _))

theorem allowance_integral (k : ℕ) (hgm : Measurable g) (hgp : ∀ x, 0 ≤ g x)
    (hg : Integrable g) :
    Integrable (allowance F h g k) ∧ (∫ y, allowance F h g k y) ≤
      (2^(2*k) * windowBound n) * (reverseBound n * ∫ x, g x) := by
  obtain ⟨hi,he⟩ := H.mix_charge hh hgm hgp hg
  refine ⟨hi.const_mul _,?_⟩
  unfold allowance
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left he (mul_nonneg (by positivity) (windowBound_nonneg _))

set_option maxHeartbeats 800000 in
theorem endpoint_average {ζ : E n → ℝ} {C : ℝ}
    (hζ : ∀ z ∈ closedBall 0 (smallRadius n), |ζ z| ≤ C)
    (hgp : ∀ x, 0 ≤ g x) (hg : Integrable g)
    (ha : ∀ᵐ z ∂volume.restrict (closedBall 0 (smallRadius n)), EnergyAt F α g (flow F h z y))
    (w : Fin k → E n) :
    (∫ z in closedBall 0 (smallRadius n), ζ z * endpoint F h α w y z)^2 ≤
      C^2 * allowance F h g k y * ‖ιMulti ℝ k w‖^2 := by
  let a := C^2 * (2^(2*k) * ‖ιMulti ℝ k w‖^2) * charge F h y
  have ha₀ : 0 ≤ a := mul_nonneg (by positivity) (H.charge_nonneg hh y)
  have hi : IntegrableOn (fun z => g (flow F h z y)) (closedBall 0 (smallRadius n)) := by
    simpa only [mix_one,flow,Function.comp_apply] using
      (H.mix_change hh zero_lt_one y hg.integrableOn).1
  have he := H.mix_factor hh zero_lt_one le_rfl y
  have hb : IntegrableOn (fun z => a * segmentFactor F h 1 y z) (closedBall 0 (smallRadius n)) :=
    he.1.const_mul _
  refine (integral_product_sq hi hb (ae_of_all _ fun _ => hgp _)
    (ae_of_all _ fun _ => mul_nonneg ha₀ (H.segmentFactor_nonneg hh zero_lt_one _ _))
    ?_).trans ?_
  · filter_upwards [ha,ae_restrict_mem measurableSet_closedBall] with z haz hz
    have hl := H.endpoint_bound hh w (mem_closedBall_zero_iff.mp hz) (hgp _) haz
    rw [mul_pow]
    have hp := pow_le_pow_left₀ (abs_nonneg _) (hζ _ hz) 2
    rw [sq_abs] at hp
    exact (mul_le_mul hp hl (sq_nonneg _) (sq_nonneg _)).trans_eq (by unfold a; ring)
  · rw [integral_const_mul]
    have he' : (∫ z in closedBall 0 (smallRadius n), segmentFactor F h 1 y z) ≤ windowBound n := he.2
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he' ha₀)
      (integral_nonneg fun _ => hgp _)).trans_eq ?_
    unfold a allowance
    ring

end Potential
end
end Dar.Gibbs
