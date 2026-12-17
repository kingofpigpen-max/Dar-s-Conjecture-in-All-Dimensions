module

public import Dar.GibbsRoot
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

@[expose] public section

/-!
# Exponential tilts of a coercive potential

Polynomially bounded continuous test functions have finite moments.
The Gaussian bound is uniform on every bounded set of tilts.
-/

open Module Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace Dar.Gibbs
open Competitor

noncomputable section

variable {n : ℕ} {F : E n → ℝ} {h c : ℝ}

def mass (F : E n → ℝ) (h : ℝ) (u x : E n) := Real.exp ((⟪u,x⟫-F x)/h)

def prob (F : E n → ℝ) (h : ℝ) (u x : E n) :=
  (∫ z, mass F h u z)⁻¹ * mass F h u x

def center (F : E n → ℝ) (h : ℝ) (u : E n) := ∫ x, prob F h u x • x

def covariance (F : E n → ℝ) (h : ℝ) (u : E n) :=
  ∫ x, prob F h u x • rankOne ℝ (x-center F h u) (x-center F h u)

theorem mass_pos (F : E n → ℝ) (h : ℝ) (u x : E n) : 0 < mass F h u x :=
  Real.exp_pos _

theorem mass_cont (hF : Continuous F) (h : ℝ) (u : E n) :
    Continuous (mass F h u) := by unfold mass; fun_prop

theorem prob_cont (hF : Continuous F) (h : ℝ) (u : E n) :
    Continuous (prob F h u) :=
  continuous_const.mul (mass_cont hF h u)

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E n → G}

/-- Continuous moments of at most polynomial growth. -/
def Growth (f : E n → G) : Prop :=
  Continuous f ∧ ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C * (1+‖x‖)^m

omit [NormedSpace ℝ G] in
theorem Growth.const (x : G) : Growth (fun _ : E n => x) :=
  ⟨continuous_const,0,‖x‖,norm_nonneg _,fun _ => by simp⟩

theorem Growth.id (n : ℕ) : Growth (fun x : E n => x) :=
  ⟨continuous_id,1,1,zero_le_one,fun _ => by simp⟩

theorem Growth.sub_const (x : E n) : Growth (fun y => y-x) := by
  refine ⟨by fun_prop,1,1+‖x‖,by positivity,fun y => ?_⟩
  refine (norm_sub_le y x).trans ?_
  rw [pow_one]
  nlinarith [norm_nonneg x,norm_nonneg y]

theorem Growth.rank {f g : E n → E n} (hf : Growth f) (hg : Growth g) :
    Growth (fun x => rankOne ℝ (f x) (g x)) := by
  obtain ⟨hf,m,C,hC,hf'⟩ := hf
  obtain ⟨hg,l,D,hD,hg'⟩ := hg
  refine ⟨((rankOne ℝ).continuous.comp hf).clm_apply hg,m+l,C*D,by positivity,fun x => ?_⟩
  rw [norm_rankOne,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (hf' x) (hg' x) (norm_nonneg _) (by positivity)

variable [NeZero n]

private theorem gaussian_integrable (n : ℕ) [NeZero n] (hc : 0 < c) (m : ℕ) :
    Integrable (fun x : E n => (1+‖x‖)^m * Real.exp (-c * ‖x‖^2)) := by
  suffices hm : ∀ l : ℕ, Integrable
      (fun x : E n => ‖x‖^l * (1+‖x‖)^m * Real.exp (-c * ‖x‖^2)) by
    simpa only [pow_zero,one_mul] using hm 0
  induction m with
  | zero =>
    intro l
    simp only [pow_zero,mul_one]
    apply (integrable_fun_norm_addHaar volume
      (f := fun x : ℝ => x^l * Real.exp (-c*x^2))).mpr
    have ht : (-1:ℝ) < (↑(finrank ℝ (E n)-1+l) : ℝ) := by exact neg_one_lt_zero.trans_le (Nat.cast_nonneg _)
    simpa only [smul_eq_mul,Real.rpow_natCast,pow_add,mul_assoc] using
      integrableOn_rpow_mul_exp_neg_mul_sq hc ht
  | succ k ih =>
    intro l
    have hw := (ih l).add (ih (l+1))
    refine hw.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply,pow_succ]
    ring

theorem growth_bound (hh : 0 < h) (hc : 0 < c)
    (hl : ∀ x, c * ‖x‖^2 ≤ F x) (hf : Growth f) (R : ℝ) :
    ∃ b : E n → ℝ, Integrable b ∧ ∀ u : E n, ‖u‖ ≤ R →
      ∀ x : E n, ‖mass F h u x • f x‖ ≤ b x := by
  obtain ⟨_,m,C,hC,hf⟩ := hf
  let d := c/(2*h)
  let B := R^2/(2*c*h)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨_,(gaussian_integrable n hd m).const_mul (Real.exp B*C),fun u hu x => ?_⟩
  have h₀ : (⟪u,x⟫-F x)/h ≤ B + -d*‖x‖^2 := by
    have ht := (real_inner_le_norm u x).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
    unfold B d
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left ht hc.le,
      mul_le_mul_of_nonneg_left (hl x) hc.le,sq_nonneg (R-c*‖x‖)]
  have ht := Real.exp_le_exp.mpr h₀
  rw [Real.exp_add] at ht
  rw [norm_smul,Real.norm_of_nonneg (mass_pos F h u x).le]
  exact (mul_le_mul ht (hf x) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem mass_integrable_smul (hF : Continuous F) (hh : 0 < h) (hc : 0 < c)
    (hl : ∀ x, c * ‖x‖^2 ≤ F x) (hf : Growth f) (u : E n) :
    Integrable (fun x => mass F h u x • f x) := by
  obtain ⟨_,hb,hs⟩ := growth_bound hh hc hl hf ‖u‖
  exact hb.mono' ((mass_cont hF h u).smul hf.1).aestronglyMeasurable
    (Eventually.of_forall (hs u le_rfl))

theorem mass_integrable (hF : Continuous F) (hh : 0 < h) (hc : 0 < c)
    (hl : ∀ x, c * ‖x‖^2 ≤ F x) (u : E n) : Integrable (mass F h u) := by
  simpa only [smul_eq_mul,mul_one] using mass_integrable_smul hF hh hc hl
    (Growth.const (1:ℝ)) u

theorem mass_integral_pos (hF : Continuous F) (hh : 0 < h) (hc : 0 < c)
    (hl : ∀ x, c * ‖x‖^2 ≤ F x) (u : E n) : 0 < ∫ x, mass F h u x :=
  integral_pos_of_integrable_nonneg_ne_zero (mass_cont hF h u)
    (mass_integrable hF hh hc hl u) (fun x => (mass_pos F h u x).le) (mass_pos F h u 0).ne'

theorem prob_pos (hF : Continuous F) (hh : 0 < h) (hc : 0 < c)
    (hl : ∀ x, c * ‖x‖^2 ≤ F x) (u x : E n) : 0 < prob F h u x :=
  mul_pos (inv_pos.mpr (mass_integral_pos hF hh hc hl u)) (mass_pos F h u x)

theorem prob_integrable_smul (hF : Continuous F) (hh : 0 < h) (hc : 0 < c)
    (hl : ∀ x, c * ‖x‖^2 ≤ F x) (hf : Growth f) (u : E n) :
    Integrable (fun x => prob F h u x • f x) := by
  simp only [prob,mul_smul]
  exact (mass_integrable_smul hF hh hc hl hf u).smul (∫ z, mass F h u z)⁻¹

theorem prob_integrable (hF : Continuous F) (hh : 0 < h) (hc : 0 < c)
    (hl : ∀ x, c * ‖x‖^2 ≤ F x) (u : E n) : Integrable (prob F h u) :=
  (mass_integrable hF hh hc hl u).const_mul _

theorem prob_integral (hF : Continuous F) (hh : 0 < h) (hc : 0 < c)
    (hl : ∀ x, c * ‖x‖^2 ≤ F x) (u : E n) : ∫ x, prob F h u x = 1 := by
  simp only [prob,integral_const_mul,inv_mul_cancel₀ (mass_integral_pos hF hh hc hl u).ne']

end

end Dar.Gibbs
