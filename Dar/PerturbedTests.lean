module

public import Dar.PerturbedDerivative
public import Dar.PerturbedCompact

@[expose] public section

/-!
# Linear upper tests for the penalty and the enlarged sum

A support inequality for a Wulff perturbation gives simultaneous bounds
for every mixed volume in the linear part of the penalty. Applying it
to the mean width as well gives the variation of the added ball.
-/

open MeasureTheory Set Filter Topology ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Perturbed
open Competitor

variable {n : ℕ} {K L K₀ L₀ X : ConvexBody (E n)}
    {t ε w : ℝ} {f : U n → ℝ}

noncomputable def test (Y : ConvexBody (E n)) (f : U n → ℝ) :=
  (n:ℝ)⁻¹ * ∫ u, f u ∂areaMeasure (n-1) Y

noncomputable def linear (K₀ L₀ K L : ConvexBody (E n)) :=
  weight K₀ L₀ * (first K₀ K / v K₀ ^ (n-1)) +
    (weight K₀ L₀)⁻¹ * (first L₀ L / v L₀ ^ (n-1))

noncomputable def penaltyTest (K₀ L₀ : ConvexBody (E n)) (f : U n → ℝ) :=
  weight K₀ L₀ * (test K₀ f / v K₀ ^ (n-1))

noncomputable def sumTest (ε : ℝ) (D : ConvexBody (E n)) (f : U n → ℝ) :=
  test (Z ε D) f + ε^2 *
    (test (unitBall n) f / volume.real (unitBall n : Set (E n))) * first (Z ε D) (unitBall n)

theorem T_eq (w ε : ℝ) (K₀ L₀ K L : ConvexBody (E n)) (m : ℝ) :
    T w ε K₀ L₀ K L m = denominator w ε (v K*v L) m (linear K₀ L₀ K L) := rfl

theorem first_test (hn : 0 < n) (Y : ConvexBody (E n)) (hf : Continuous f)
    (hx : ∀ u, h X u ≤ h K u + t*f u) :
    first Y X ≤ first Y K + t*test Y f := by
  let μ := areaMeasure (n-1) Y
  have hi (g : U n → ℝ) (hg : Continuous g) : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have h₁ := hi (h X) (Convex.continuous_innerSupportFun_sphere X)
  have h₂ := hi (h K) (Convex.continuous_innerSupportFun_sphere K)
  have h₃ := hi (fun u => t*f u) (hf.const_mul t)
  have ht := integral_mono h₁ (h₂.add h₃) hx
  simp only [Pi.add_apply] at ht
  rw [integral_add h₂ h₃, integral_const_mul] at ht
  rw [first_eq_pair hn,first_eq_pair hn,Dual.pair,Dual.pair,test,
    mul_left_comm t,← mul_add]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

theorem penalty_test (hn : 0 < n) (K₀ L₀ L : ConvexBody (E n)) (hf : Continuous f)
    (hx : ∀ u, h X u ≤ h K u + t*f u) :
    linear K₀ L₀ X L ≤ linear K₀ L₀ K L + t*penaltyTest K₀ L₀ f := by
  have hw : 0 ≤ weight K₀ L₀ := Real.sqrt_nonneg _
  unfold linear penaltyTest
  refine (add_le_add_left
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (first_test hn K₀ hf hx)
      (pow_nonneg (v_nonneg K₀) (n-1))) hw) _).trans_eq ?_
  ring

theorem sum_test (hn : 0 < n) (ε : ℝ) (L : ConvexBody (E n)) (hf : Continuous f)
    (hx : ∀ u, h X u ≤ h K u + t*f u) :
    first (Z ε (K+L)) (Z ε (X+L)) ≤
      volume.real (Z ε (K+L) : Set (E n)) + t*sumTest ε (K+L) f := by
  let Y := Z ε (K+L)
  let B := unitBall n
  have hs : ∀ u, h (X+L) u ≤ h (K+L) u + t*f u := by
    intro u
    simp only [h,innerSupportFun_add]
    have he := hx u
    unfold h at he
    linarith only [he]
  have h₁ := first_test hn Y hf hs
  have h₂ := div_le_div_of_nonneg_right (first_test hn B hf hs)
    (measureReal_nonneg (μ := volume) (s := (B : Set (E n))))
  have h₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (sq_nonneg ε))
    (first_nonneg Y B)
  have he (D : ConvexBody (E n)) :
      first Y (Z ε D) = first Y D + ε^2*(first B D / volume.real (B : Set (E n)))*first Y B := by
    rw [Z, first, mixedQuermassintegral_add_right hn,← first,← first,σ,
      first_smul hn (mul_nonneg (sq_nonneg ε) (width_nonneg D))]
    rfl
  rw [← first_self hn]
  change first Y (Z ε (X+L)) ≤ first Y (Z ε (K+L)) + t*_
  rw [he,he]
  refine (add_le_add h₁ h₃).trans_eq ?_
  unfold sumTest
  dsimp only [B,Y]
  ring

end Dar.Perturbed
