module

public import Dar.Rolling

@[expose] public section

/-!
# Growth of squared support functions

For a body possessing a ball summand, the second difference of its
two-homogeneous potential controls the squared length of the increment.
The curvature of the ball controls the angular displacement. The
first difference of the support function then controls the radial part.
-/

open Set ConvexBody Convex Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise

namespace Dar.Rolling
open Competitor

variable {n : ℕ} {K : ConvexBody (E n)} {σ : ℝ}

theorem exists_support_lip (K : ConvexBody (E n)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x y : E n, |K.innerSupportFun x - K.innerSupportFun y| ≤ R * ‖x-y‖ := by
    obtain ⟨R, hR⟩ := K.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
    have h (x y : E n) : K.innerSupportFun x - K.innerSupportFun y ≤ |R| * ‖x-y‖ := by
      obtain ⟨v, hv, he⟩ := K.exists_mem_inner_eq_innerSupportFun x
      have hle : ‖v‖ ≤ |R| := (hR v hv).trans (le_abs_self _)
      have hu := (abs_real_inner_le_norm v (x-y)).trans
        (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
      rw [inner_sub_right, he] at hu
      linarith only [le_trans (le_abs_self _) hu, K.inner_le_innerSupportFun y hv]
    exact ⟨|R|, abs_nonneg _, fun x y => abs_sub_le_iff.mpr
      ⟨h x y, by simpa only [norm_sub_rev y x] using h y x⟩⟩

theorem support_nonneg (hK : (0 : E n) ∈ K) (x : E n) : 0 ≤ K.innerSupportFun x := by
  simpa using K.inner_le_innerSupportFun x hK

theorem support_diff_nonneg (K : ConvexBody (E n)) (x y : E n) :
    0 ≤ K.innerSupportFun (x+y) + K.innerSupportFun (x-y) - 2*K.innerSupportFun x := by
  have h := K.innerSupportFun_add_le (x+y) (x-y)
  rw [show x+y+(x-y) = (2:ℝ) • x by module, innerSupportFun_smul_of_nonneg _ _ (by norm_num)] at h
  exact sub_nonneg.mpr h

theorem convex_F (hK : (0 : E n) ∈ K) : ConvexOn ℝ univ (F K) := by
  have h : ConvexOn ℝ univ K.innerSupportFun := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb _
    simpa only [smul_eq_mul, innerSupportFun_smul_of_nonneg _ _ ha,
      innerSupportFun_smul_of_nonneg _ _ hb] using K.innerSupportFun_add_le (a • x) (b • y)
  have h' := (h.pow (fun x _ => support_nonneg hK x) 2).smul
    (show (0 : ℝ) ≤ 2⁻¹ by norm_num)
  unfold F
  simpa only [Pi.pow_apply, smul_eq_mul, div_eq_inv_mul] using h'

theorem continuous_F (K : ConvexBody (E n)) : Continuous (F K) := by
  obtain ⟨R, hr, hb⟩ := exists_support_lip K
  have h : LipschitzWith ⟨R, hr⟩ K.innerSupportFun := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
    rw [Real.dist_eq, dist_eq_norm]
    exact hb x y
  exact (h.continuous.pow 2).div_const 2

/-- Compare x + y with the point of the same norm on the ray through x. -/
private theorem angular {x y u : E n} (hu : ‖u‖ = 1) (hx : ‖x‖ • u = x)
    (hy : ‖y‖ ≤ ‖x‖) :
    ‖x+y - ‖x+y‖ • u‖^2 ≤ 4 * ‖x‖ * (‖x+y‖ + ‖x-y‖ - 2*‖x‖) := by
  have hs (v : E n) : ⟪v, u⟫ ≤ ‖v‖ := by
    simpa only [hu, mul_one] using (le_abs_self _).trans (abs_real_inner_le_norm v u)
  have he : ⟪x, u⟫ = ‖x‖ := by
    calc
      _ = ⟪‖x‖ • u, u⟫ := congrArg (fun v => ⟪v,u⟫) hx.symm
      _ = ‖x‖ := by rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu]; ring
  have hu₁ : 0 ≤ ‖x+y‖ - ⟪x+y, u⟫ := sub_nonneg.mpr (hs _)
  have hu₂ : ‖x+y‖ - ⟪x+y, u⟫ ≤ ‖x+y‖ + ‖x-y‖ - 2 * ‖x‖ := by
    have h := hs (x-y)
    rw [inner_sub_left, he] at h
    rw [inner_add_left, he]
    linarith
  have hp : 2 * ‖x+y‖ ≤ 4 * ‖x‖ := by linarith [norm_add_le x y]
  calc
    _ = 2 * ‖x+y‖ * (‖x+y‖ - ⟪x+y,u⟫) := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hu,
        Real.norm_of_nonneg (norm_nonneg _)]
      ring
    _ ≤ _ := mul_le_mul hp hu₂ hu₁ (by positivity)

private theorem radial {x y u : E n} (hu : ‖u‖ = 1) (hx : ‖x‖ • u = x)
    (hσ : 0 < σ) (hle : σ ≤ K.innerSupportFun u) {R : ℝ}
    (hlip : ∀ v w : E n, |K.innerSupportFun v - K.innerSupportFun w| ≤ R * ‖v-w‖) :
    σ * ‖y‖ ≤ |K.innerSupportFun (x+y) - K.innerSupportFun x| +
      (σ + R) * ‖x+y - ‖x+y‖ • u‖ := by
  let p := ‖x+y‖ • u
  have he : K.innerSupportFun p - K.innerSupportFun x = (‖x+y‖ - ‖x‖) * K.innerSupportFun u := by
    rw [sub_mul, ←innerSupportFun_smul_of_nonneg K u (norm_nonneg x), hx]
    exact congrArg (fun a => a - K.innerSupportFun x)
      (innerSupportFun_smul_of_nonneg K u (norm_nonneg (x+y)))
  have h₁ : ‖p - x‖ = |‖x+y‖ - ‖x‖| := by
    calc
      _ = ‖‖x+y‖ • u - ‖x‖ • u‖ := by rw [hx]
      _ = _ := by rw [←sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs]
  have h₂ : σ * ‖p - x‖ ≤ |K.innerSupportFun p - K.innerSupportFun x| := by
    rw [he, abs_mul, abs_of_pos (hσ.trans_le hle), h₁, mul_comm σ]
    exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
  have h₃ : |K.innerSupportFun p - K.innerSupportFun x| ≤
      |K.innerSupportFun (x+y) - K.innerSupportFun x| + R * ‖x+y-p‖ := by
    have h := abs_add_le (K.innerSupportFun (x+y) - K.innerSupportFun x)
      (K.innerSupportFun p - K.innerSupportFun (x+y))
    rw [show K.innerSupportFun (x+y) - K.innerSupportFun x +
      (K.innerSupportFun p - K.innerSupportFun (x+y)) = K.innerSupportFun p -
      K.innerSupportFun x by ring, abs_sub_comm (K.innerSupportFun p) (K.innerSupportFun (x+y))] at h
    exact h.trans (add_le_add le_rfl (hlip _ _))
  have ht := norm_add_le (x+y-p) (p-x)
  rw [show x+y-p+(p-x) = y by abel] at ht
  change σ * ‖y‖ ≤ _ + (σ + R) * ‖x+y - p‖
  linarith only [mul_le_mul_of_nonneg_left ht hσ.le, h₂, h₃]

private theorem second_estimate (hK : (0 : E n) ∈ K) (hσ : 0 < σ)
    (x y : E n) :
    let Z := K + σ • unitBall n
    let D := F Z (x+y) + F Z (x-y) - 2 * F Z x
    σ^2 * (‖x‖ * (‖x+y‖ + ‖x-y‖ - 2 * ‖x‖)) ≤ D ∧
      (Z.innerSupportFun (x+y) - Z.innerSupportFun x)^2 ≤ 2 * D := by
  intro Z D
  have hd := support_diff_nonneg K x y
  have hn := support_diff_nonneg (unitBall n) x y
  simp only [innerSupportFun_unitBall] at hn
  have hZ (v : E n) : Z.innerSupportFun v = K.innerSupportFun v + σ * ‖v‖ := by
    unfold Z
    rw [innerSupportFun_add, innerSupportFun_smul hσ.le,
      innerSupportFun_unitBall]
  have hlow : σ * ‖x‖ ≤ Z.innerSupportFun x := by
    rw [hZ]
    exact le_add_of_nonneg_left (support_nonneg hK _)
  have hcomp : σ * (‖x+y‖ + ‖x-y‖ - 2*‖x‖) ≤
      Z.innerSupportFun (x+y) + Z.innerSupportFun (x-y) - 2 * Z.innerSupportFun x := by
    rw [hZ, hZ, hZ]
    linarith only [hd]
  have h := mul_le_mul hlow hcomp (mul_nonneg hσ.le hn)
    ((mul_nonneg hσ.le (norm_nonneg x)).trans hlow)
  have h' := mul_nonneg (mul_nonneg hσ.le (norm_nonneg x)) (mul_nonneg hσ.le hn)
  have hp := sq_nonneg (Z.innerSupportFun (x+y) - Z.innerSupportFun x)
  have hm := sq_nonneg (Z.innerSupportFun (x-y) - Z.innerSupportFun x)
  unfold D F
  constructor <;> linarith only [h, h', hp, hm]

/-- A ball summand gives a positive lower bound on the second
differences of the squared support function, uniform away from the
vertex in all increments of length at most the base radius. -/
theorem diff_lower (hK : (0 : E n) ∈ K) (hσ : 0 < σ) :
    ∃ b : ℝ, 0 < b ∧ ∀ x : E n, x ≠ 0 → ∀ᶠ y : E n in 𝓝 0,
      b * ‖y‖^2 ≤ F (K+σ • unitBall n) (x+y) + F (K+σ • unitBall n) (x-y) -
        2*F (K+σ • unitBall n) x := by
  let Z := K + σ • unitBall n
  obtain ⟨R, hR, hlip⟩ := exists_support_lip Z
  let C := 4 * σ^2 + 8 * (σ+R)^2
  have hC : 0 < C := by unfold C; positivity
  refine ⟨σ^4 / C, by positivity, fun x hx => ?_⟩
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hx
  have hu' : ‖x‖ • u = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _
  have hle : σ ≤ Z.innerSupportFun u := by
    unfold Z
    rw [innerSupportFun_add, innerSupportFun_smul hσ.le, innerSupportFun_unitBall, hu, mul_one]
    exact le_add_of_nonneg_left (support_nonneg hK u)
  filter_upwards [Metric.ball_mem_nhds (0 : E n) (norm_pos_iff.mpr hx)] with y hy
  have hsmall : ‖y‖ ≤ ‖x‖ := (mem_ball_zero_iff.mp hy).le
  let V := ‖x+y - ‖x+y‖ • u‖
  let X := |Z.innerSupportFun (x+y) - Z.innerSupportFun x|
  let D := F Z (x+y) + F Z (x-y) - 2*F Z x
  obtain ⟨h₁, h₂⟩ := second_estimate hK hσ x y
  have h₃ : σ^2 * V^2 ≤ 4 * D := by
    have h := mul_le_mul_of_nonneg_left (angular hu hu' hsmall) (sq_nonneg σ)
    unfold V D Z
    linarith only [h, h₁]
  have h₄ : σ^2 * ‖y‖^2 ≤ 4 * D + 2 * (σ+R)^2 * V^2 := by
    have h : σ * ‖y‖ ≤ X + (σ+R)*V := radial hu hu' hσ hle hlip
    have h' : X^2 ≤ 2 * D := by unfold X; rw [sq_abs]; exact h₂
    linarith only [h', pow_le_pow_left₀ (mul_nonneg hσ.le (norm_nonneg y)) h 2,
      sq_nonneg (X - (σ+R)*V)]
  change σ^4 / C * ‖y‖^2 ≤ D
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  unfold C
  linarith only [mul_le_mul_of_nonneg_left h₄ (sq_nonneg σ),
    mul_le_mul_of_nonneg_left h₃ (sq_nonneg (σ+R))]

end Dar.Rolling
