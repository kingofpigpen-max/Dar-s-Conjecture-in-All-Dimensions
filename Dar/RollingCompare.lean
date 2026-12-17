module

public import Dar.RollingGrowth
public import Dar.RollingHessian

@[expose] public section

/-!
# Second differences under Minkowski addition

The second difference of the support function increases under
addition. For its square the only possible loss comes from first
differences. Their squares are controlled by the ball summand.
-/

open Set ConvexBody Convex Metric Filter Topology
open scoped Pointwise

namespace Dar.Rolling
open Competitor

variable {n : ℕ} {K L : ConvexBody (E n)} {σ : ℝ}

private theorem diff_upper (hK : (0 : E n) ∈ K) (hL : (0 : E n) ∈ L)
    {R : ℝ} (hlip : ∀ x y : E n, |K.innerSupportFun x - K.innerSupportFun y| ≤ R * ‖x-y‖)
    (x y : E n) :
    F K (x+y) + F K (x-y) - 2*F K x ≤
      F (K+L) (x+y) + F (K+L) (x-y) - 2*F (K+L) x + R^2 * ‖y‖^2 := by
  have hs (z : E n) (hz : ‖z-x‖ = ‖y‖) :
      (K.innerSupportFun z - K.innerSupportFun x)^2 ≤ R^2 * ‖y‖^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hlip z x) 2
    rwa [sq_abs, hz, mul_pow] at h
  have hp := hs (x+y) (by rw [add_sub_cancel_left])
  have hm := hs (x-y) (by rw [show x-y-x = -y by abel, norm_neg])
  have hd : K.innerSupportFun x *
      (K.innerSupportFun (x+y) + K.innerSupportFun (x-y) - 2*K.innerSupportFun x) ≤
      (K+L).innerSupportFun x *
      ((K+L).innerSupportFun (x+y) + (K+L).innerSupportFun (x-y) -
        2*(K+L).innerSupportFun x) := by
    simp only [innerSupportFun_add]
    apply mul_le_mul (le_add_of_nonneg_right (support_nonneg hL _)) _
      (support_diff_nonneg K x y) (add_nonneg (support_nonneg hK _) (support_nonneg hL _))
    linarith only [support_diff_nonneg L x y]
  unfold F
  linarith only [hd, hp, hm, sq_nonneg ((K+L).innerSupportFun (x+y) - (K+L).innerSupportFun x),
    sq_nonneg ((K+L).innerSupportFun (x-y) - (K+L).innerSupportFun x)]

private theorem zero_add_mem (hK : (0 : E n) ∈ K) (hL : (0 : E n) ∈ L) :
    (0 : E n) ∈ K+L := by
  change (0 : E n) ∈ ((K+L : ConvexBody (E n)) : Set (E n))
  rw [coe_add]
  exact ⟨0,hK,0,hL,zero_add _⟩

/-- The potential of the enlarged sum controls both the potential of
the first summand and a positive multiple of the squared norm. -/
theorem diff_compare (hK : (0 : E n) ∈ K) (hL : (0 : E n) ∈ L) (hσ : 0 < σ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x : E n, x ≠ 0 → ∀ᶠ y : E n in 𝓝 0,
      a * (F K (x+y) + F K (x-y) - 2*F K x) ≤ F (K+L+σ • unitBall n) (x+y) +
        F (K+L+σ • unitBall n) (x-y) - 2*F (K+L+σ • unitBall n) x ∧
      b * ‖y‖^2 ≤ F (K+L+σ • unitBall n) (x+y) + F (K+L+σ • unitBall n) (x-y) -
        2*F (K+L+σ • unitBall n) x := by
  obtain ⟨R,_,hlip⟩ := exists_support_lip K
  obtain ⟨b,hb,hb'⟩ := diff_lower (zero_add_mem hK hL) hσ
  have hB : (0 : E n) ∈ σ • unitBall n := by
    change (0 : E n) ∈ ((σ • unitBall n : ConvexBody (E n)) : Set (E n))
    rw [coe_smul, coe_unitBall]
    exact ⟨0,by simp,smul_zero _⟩
  have hpos : 0 < b + R^2 := by positivity
  refine ⟨b / (b + R^2),b,div_pos hb hpos,hb,fun x hx => ?_⟩
  filter_upwards [hb' x hx] with y hy
  refine ⟨?_,hy⟩
  have hu := diff_upper hK (zero_add_mem hL hB) hlip x y
  rw [← add_assoc K L] at hu
  rw [div_mul_eq_mul_div,div_le_iff₀ hpos]
  linarith only [mul_le_mul_of_nonneg_left hu hb.le, mul_le_mul_of_nonneg_left hy (sq_nonneg R)]

end Dar.Rolling
