module

public import Dar.GibbsReverse
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# Integrated bounds for the averaging operator

Integrate first with respect to the image point. The reverse
section bound applies to the Jacobian factor and also to unit weight.
The same constant works throughout the second half of the homotopy.
-/

open Module Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace
namespace Dar.Gibbs
open Competitor

variable {n : ℕ} {F : E n → ℝ} {h s : ℝ}

private theorem positive_fubini {a : E n → E n → ℝ} {g : E n → ℝ}
    (hm : Measurable (Function.uncurry a)) (hp : ∀ y x, 0 ≤ a y x)
    (hg : Integrable g) (he : ∀ x, Integrable (fun y => a y x) ∧ (∫ y, a y x) ≤ g x) :
    Integrable (fun y => ∫ x, a y x) ∧ (∫ y, ∫ x, a y x) ≤ ∫ x, g x := by
  have hi : Integrable (fun x => ∫ y, a y x) :=
    hg.mono_nonneg hm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable
      (ae_of_all _ fun x => integral_nonneg fun y => hp y x)
      (ae_of_all _ fun x => (he x).2)
  have hf : Integrable (Function.uncurry a) (volume.prod volume) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun x => (he x).1,?_⟩
    simpa only [Function.uncurry_apply_pair,Real.norm_eq_abs,abs_of_nonneg (hp _ _)]
      using hi
  refine ⟨hf.integral_prod_left,?_⟩
  rw [integral_integral_swap hf]
  exact integral_mono hi hg (fun x => (he x).2)

namespace Potential

variable [NeZero n] (H : Potential F) (hh : 0 < h)
include H hh

set_option maxHeartbeats 700000 in
theorem mix_weighted (hs : 1/2 ≤ s) (hs' : s ≤ 1)
    {b : E n → ℝ} (hm : Measurable b) (hp : ∀ y, 0 ≤ b y) (hb : ∀ y, b y ≤ charge F h y)
    {g : E n → ℝ} (hgm : Measurable g) (hgp : ∀ x, 0 ≤ g x) (hg : Integrable g) :
    let f := fun y => b y * ∫ z in closedBall 0 (smallRadius n), g (mix F h s y z)
    Integrable f ∧ (∫ y, f y) ≤ reverseBound n * (∫ x, g x) := by
  have hs₀ : 0 < s := by linarith
  let k := fun y => b y * (jacobianZ F h s y)⁻¹
  have hk : Measurable k := hm.mul (H.jacobianZ_continuous hh s).measurable.inv
  have hk' (y : E n) : 0 ≤ k y := mul_nonneg (hp y) (inv_nonneg.mpr (H.jacobianZ_pos hh hs₀ y).le)
  let a := fun y x => (window F h s y).indicator (fun x => k y * g x) x
  have ha : Measurable (Function.uncurry a) := by
    have ha' := ((hk.comp (measurable_fst (β := E n))).mul
      (hgm.comp measurable_snd)).indicator (H.window_graph hh hs₀)
    exact ha'
  have hap (y x : E n) : 0 ≤ a y x :=
    indicator_nonneg (fun x _ => mul_nonneg (hk' y) (hgp x)) _
  have hr (x : E n) : Integrable (fun y => a y x) ∧ (∫ y, a y x) ≤ reverseBound n * g x := by
    let B := {y | x ∈ window F h s y}
    have hB : MeasurableSet B := (H.window_graph hh hs₀).preimage
      (measurable_id.prodMk measurable_const)
    have hsx := H.reverse_kernel hh hs hs' x MeasurableSet.univ hm hp hb
    dsimp only at hsx
    rw [univ_inter] at hsx
    have he : (fun y => a y x) = B.indicator (fun y => k y * g x) := by
      ext y
      by_cases hy : x ∈ window F h s y
      · rw [indicator_of_mem (show y ∈ B from hy)]
        exact indicator_of_mem hy _
      · rw [indicator_of_notMem (show y ∉ B from hy)]
        exact indicator_of_notMem hy _
    rw [he,integrable_indicator_iff hB,integral_indicator hB,integral_mul_const]
    exact ⟨hsx.1.mul_const _,mul_le_mul_of_nonneg_right hsx.2 (hgp x)⟩
  have hl := positive_fubini ha hap (hg.const_mul (reverseBound n)) hr
  have he : (fun y => ∫ x, a y x) =
      fun y => b y * ∫ z in closedBall 0 (smallRadius n), g (mix F h s y z) := by
    ext y
    rw [show (∫ x, a y x) = _ from integral_indicator (f := fun x => k y * g x)
        (window_measurable F h s y),
      integral_const_mul,(H.mix_change hh hs₀ y hg.integrableOn).2,← mul_assoc]
  rw [he,integral_const_mul (reverseBound n) g] at hl
  exact hl

theorem mix_charge {g : E n → ℝ} (hgm : Measurable g) (hgp : ∀ x, 0 ≤ g x)
    (hg : Integrable g) :
    let f := fun y => charge F h y *
      ∫ z in closedBall 0 (smallRadius n), g (T F h z (gradient F y))
    Integrable f ∧ (∫ y, f y) ≤ reverseBound n * (∫ x, g x) := by
  simpa only [mix_one] using H.mix_weighted hh (by norm_num : (1:ℝ)/2 ≤ 1) le_rfl
    (H.charge_measurable hh) (H.charge_nonneg hh) (fun _ => le_rfl) hgm hgp hg

theorem mix_integral (hs : 1/2 ≤ s) (hs' : s ≤ 1)
    {g : E n → ℝ} (hgm : Measurable g) (hgp : ∀ x, 0 ≤ g x) (hg : Integrable g) :
    let f := fun y => ∫ z in closedBall 0 (smallRadius n), g (mix F h s y z)
    Integrable f ∧ (∫ y, f y) ≤ reverseBound n * (∫ x, g x) := by
  simpa only [one_mul] using H.mix_weighted hh hs hs' (b := fun _ => 1)
    measurable_const (fun _ => zero_le_one) (H.charge_one_le hh) hgm hgp hg

end Potential
end Dar.Gibbs
