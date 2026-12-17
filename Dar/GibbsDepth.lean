module

public import Dar.GibbsRoot
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-!
# Dimension bounds for a log-concave density

A homothety of ratio one half about a minimizer gives the exponential
moment directly. The same homothety about any point of the unit
sublevel set bounds its displacement in covariance coordinates.
-/

open Module Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace Dar.Gibbs
open Competitor

variable {n : ℕ} {p D : E n → ℝ} {b y : E n} {A : E n →L[ℝ] E n}

/-- Centered moments and the convex exponent, normalized at a minimum. -/
structure Depth (p D : E n → ℝ) (b y : E n) (A : E n →L[ℝ] E n) : Prop where
  convex : ConvexOn ℝ univ D
  continuous_D : Continuous D
  nonneg : ∀ x, 0 ≤ D x
  zero : D y = 0
  ratio : ∀ x, p x = p y * Real.exp (-D x)
  pos : 0 < p y
  mass : (∫ x, p x) = 1
  center : ∀ v, (∫ x, p x * ⟪x-b,v⟫) = 0
  covariance : ∀ v, (∫ x, p x * ⟪x-b,v⟫^2) = ‖A v‖^2
  linear : ∀ v, Integrable (fun x => p x * ⟪x-b,v⟫)
  square : ∀ v, Integrable (fun x => p x * ⟪x-b,v⟫^2)
  symmetric : A.IsPositive
  regular : A.IsInvertible

namespace Depth

variable (h : Depth p D b y A)
include h

theorem positive (x : E n) : 0 < p x := by
  rw [h.ratio x]
  exact mul_pos h.pos (Real.exp_pos _)

theorem integrable : Integrable p := by
  by_contra h'
  exact one_ne_zero (h.mass.symm.trans (integral_undef h'))

theorem continuous_p : Continuous p := by
  have he : p = fun x => p y * Real.exp (-D x) := funext h.ratio
  rw [he]
  exact continuous_const.mul h.continuous_D.neg.rexp

omit h in
theorem contract_integral (f : E n → ℝ) (a : E n) :
    (∫ x, f ((1/2 : ℝ) • x + (1/2 : ℝ) • a)) = (2:ℝ)^n * ∫ x, f x := by
  rw [Measure.integral_comp_smul volume (fun x => f (x + (1/2 : ℝ) • a)) (1/2),
    integral_add_right_eq_self,finrank_euclideanSpace,Fintype.card_fin,
    abs_of_pos (by positivity),← inv_pow,one_div,inv_inv,smul_eq_mul]

omit h in
theorem integrable_contract {f : E n → ℝ} (hf : Integrable f) (a : E n) :
    Integrable (fun x => f ((1/2 : ℝ) • x + (1/2 : ℝ) • a)) :=
  (hf.comp_add_right ((1/2 : ℝ) • a)).comp_smul (by norm_num)

theorem contract (x z : E n) :
    p x * Real.exp ((D x - D z)/2) ≤ p ((1/2 : ℝ) • x+(1/2 : ℝ) • z) := by
  rw [h.ratio x,h.ratio (_+_),mul_assoc,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) h.pos.le
  have hv := h.convex.2 (mem_univ x) (mem_univ z) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [smul_eq_mul,smul_eq_mul] at hv
  linarith

theorem tail :
    Integrable (fun x => p x * Real.exp (D x / 2)) ∧
      (∫ x, p x * Real.exp (D x / 2)) ≤ (2:ℝ)^n := by
  have he (x : E n) : p x * Real.exp (D x / 2) ≤ p ((1/2 : ℝ) • x+(1/2 : ℝ) • y) := by
    simpa only [h.zero,sub_zero] using h.contract x y
  have hi := integrable_contract h.integrable y
  have h' := hi.mono_nonneg
    (h.continuous_p.mul (h.continuous_D.div_const 2).rexp).aestronglyMeasurable
    (ae_of_all _ fun x => mul_nonneg (h.positive x).le (Real.exp_pos _).le)
    (ae_of_all _ he)
  refine ⟨h',(integral_mono h' hi he).trans_eq ?_⟩
  rw [contract_integral,h.mass,mul_one]

theorem unit_projection (v z : E n) (hz : D z ≤ 1) :
    ⟪z-b,v⟫^2 ≤ 4 * Real.exp 1 * (2:ℝ)^n * ‖A v‖^2 := by
  let t := ⟪z-b,v⟫
  let f (x : E n) := p x * ⟪x-b,v⟫^2
  let g (x : E n) := p x * ⟪x-b,v⟫
  have hf : Integrable f := h.square v
  have hg : Integrable g := h.linear v
  have hle (x : E n) :
      2*t*g x + t^2*p x ≤ 4*Real.exp 1 * f ((1/2 : ℝ) • x+(1/2 : ℝ) • z) := by
    have hc : p x ≤ Real.exp 1 * p ((1/2 : ℝ) • x+(1/2 : ℝ) • z) := by
      apply (le_mul_of_one_le_left (h.positive x).le
        (Real.one_le_exp (show 0 ≤ 1+(D x-D z)/2 by linarith [h.nonneg x]))).trans
      rw [Real.exp_add,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact h.contract x z) (Real.exp_pos _).le
    have he : ⟪(1/2 : ℝ) • x+(1/2 : ℝ) • z-b,v⟫ = (⟪x-b,v⟫+t)/2 := by
      simp only [t,inner_sub_left,inner_add_left,real_inner_smul_left]
      ring
    unfold g f
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (⟪x-b,v⟫+t)),
      mul_nonneg (h.positive x).le (sq_nonneg ⟪x-b,v⟫)]
  have hi := hg.const_mul (2*t)
  have hj := h.integrable.const_mul (t^2)
  have H := integral_mono (hi.add hj)
    ((integrable_contract hf z).const_mul (4*Real.exp 1)) hle
  simp only [Pi.add_apply] at H
  rw [integral_add hi hj,integral_const_mul,integral_const_mul,integral_const_mul,contract_integral,
    show (∫ x, g x) = 0 from h.center v,show (∫ x, f x) = ‖A v‖^2 from h.covariance v,
    h.mass,mul_zero,zero_add,mul_one,← mul_assoc] at H
  exact H

end Depth
end Dar.Gibbs
