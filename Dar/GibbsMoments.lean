module

public import Dar.GibbsDepth

@[expose] public section

/-!
# Normalized sections and the third moment

The unit section lies in a dimension-dependent covariance ellipsoid.
Convexity turns that single inclusion into a pointwise bound at every
depth. Integrating its cube costs only the exponential moment.
-/

open Module Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace Dar.Gibbs
open Competitor

noncomputable def width (n : ℕ) : ℝ := Real.sqrt (4 * Real.exp 1 * 2^n)
noncomputable def thirdBound (n : ℕ) : ℝ := (4 * width n)^3 * 6 * Real.exp (1/2) * 2^n

theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity

theorem thirdBound_pos (n : ℕ) : 0 < thirdBound n := by
  have := width_pos n
  unfold thirdBound
  positivity

variable {n : ℕ} {p D : E n → ℝ} {b y : E n} {A : E n →L[ℝ] E n}

namespace Depth

variable (h : Depth p D b y A)
include h

theorem cancel (x : E n) : A (A.inverse x) = x :=
  (h.regular.inverse_apply_eq.mp rfl).symm

theorem inner (x v : E n) : ⟪A x,v⟫ = ⟪x,A v⟫ :=
  h.symmetric.isSymmetric x v

theorem dual (x v : E n) : ⟪x,v⟫ ≤ ‖A.inverse x‖ * ‖A v‖ := by
  rw [← h.cancel x, h.inner, h.regular.inverse_apply_eq.mpr (rfl : A (A.inverse x) = _)]
  exact real_inner_le_norm _ _

theorem unit_bound (z : E n) (hz : D z ≤ 1) : ‖A.inverse (z-b)‖ ≤ width n := by
  let a := A.inverse (z-b)
  have hv := h.unit_projection (A.inverse a) z hz
  have he : ⟪z-b,A.inverse a⟫ = ‖a‖^2 := by
    rw [← show A a = z-b from h.cancel _,h.inner,h.cancel,real_inner_self_eq_norm_sq]
  rw [he,h.cancel] at hv
  change ‖a‖ ≤ _
  unfold width
  apply Real.le_sqrt_of_sq_le
  rcases eq_or_ne a 0 with ha | ha
  · rw [ha,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
    positivity
  exact le_of_mul_le_mul_right (by rwa [← sq]) (pow_pos (norm_pos_iff.mpr ha) 2)

theorem general_bound (x : E n) : ‖A.inverse (x-b)‖ ≤ 2 * width n * (D x + 1) := by
  have hp := h.nonneg x
  let t := (D x+1)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  let z := t • x+(1-t) • y
  have hz : D z ≤ 1 := by
    refine (h.convex.2 (mem_univ x) (mem_univ y) ht.le (sub_nonneg.mpr ht')
      (by ring)).trans ?_
    rw [h.zero,smul_eq_mul,smul_zero,add_zero]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le).trans_eq
      (inv_mul_cancel₀ (by positivity : D x+1 ≠ 0))
  have h₁ := h.unit_bound z hz
  have h₂ := h.unit_bound y (h.zero.le.trans zero_le_one)
  have he : t • (x-b) = z-b-(1-t) • (y-b) := by
    dsimp only [z]
    simp only [smul_sub,sub_smul,one_smul]
    abel
  have hm : t * ‖A.inverse (x-b)‖ ≤ 2 * width n := by
    rw [← Real.norm_of_nonneg ht.le,← norm_smul,← map_smul,he,map_sub,map_smul]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht')]
    linarith [mul_nonneg ht.le (norm_nonneg (A.inverse (y-b)))]
  rwa [show t = (D x+1)⁻¹ from rfl,inv_mul_le_iff₀ (by positivity : 0 < D x+1),mul_comm (D x+1)] at hm

theorem third : Integrable (fun x => p x * ‖A.inverse (x-b)‖^3) ∧
    (∫ x, p x * ‖A.inverse (x-b)‖^3) ≤ thirdBound n := by
  let c := (4 * width n)^3 * 6 * Real.exp (1/2)
  have ht := h.tail
  have h₀ := width_pos n
  have hc : 0 < c := by unfold c; positivity
  have hle (x : E n) :
      p x * ‖A.inverse (x-b)‖^3 ≤ c * (p x * Real.exp (D x / 2)) := by
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (h.general_bound x) 3
    have h₂ := Real.pow_div_factorial_le_exp ((D x + 1)/2) (by linarith [h.nonneg x]) 3
    rw [add_div,Real.exp_add] at h₂
    norm_num [Nat.factorial] at h₂
    have h₃ : ‖A.inverse (x-b)‖^3 ≤ c * Real.exp (D x / 2) := by
      refine h₁.trans ?_
      unfold c
      nlinarith only [mul_le_mul_of_nonneg_left h₂ (pow_nonneg h₀.le 3)]
    exact (mul_le_mul_of_nonneg_left h₃ (h.positive x).le).trans_eq (by ring)
  have hg := ht.1.const_mul c
  have hm : Continuous (fun x => p x * ‖A.inverse (x-b)‖^3) :=
    h.continuous_p.mul (by fun_prop)
  have hi := hg.mono_nonneg hm.aestronglyMeasurable
    (ae_of_all _ fun x => mul_nonneg (h.positive x).le (by positivity)) (ae_of_all _ hle)
  refine ⟨hi,(integral_mono hi hg hle).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ht.2 hc.le

end Depth
end Dar.Gibbs
