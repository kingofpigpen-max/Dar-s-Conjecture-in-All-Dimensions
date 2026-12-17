module

public import Dar.GibbsMoments
public import Dar.GibbsFactor

@[expose] public section

/-!
# The inner covariance ellipsoid

Every one-dimensional marginal has a first absolute moment bounded
below by a multiple of its standard deviation. Testing this at a
supporting plane controls the depth at the center and near it.
-/

open Module Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
namespace Dar.Gibbs
open Competitor

noncomputable def innerSize (n : ℕ) : ℝ := (16*thirdBound n)⁻¹
noncomputable def height (n : ℕ) : ℝ :=
  (innerSize n + width n) * (32 * thirdBound n * 2^n)

theorem innerSize_pos (n : ℕ) : 0 < innerSize n :=
  inv_pos.mpr (mul_pos (by norm_num) (thirdBound_pos n))

theorem height_pos (n : ℕ) : 0 < height n := by
  have := innerSize_pos n
  have := width_pos n
  have := thirdBound_pos n
  unfold height
  positivity

variable {n : ℕ} {p D : E n → ℝ} {b y : E n} {A : E n →L[ℝ] E n}

namespace Depth

variable (h : Depth p D b y A)
include h

theorem abs_dual (x v : E n) : |⟪x,v⟫| ≤ ‖A.inverse x‖ * ‖A v‖ := by
  rw [← h.cancel x,h.inner,h.regular.inverse_apply_eq.mpr (rfl : A (A.inverse x) = _)]
  exact abs_real_inner_le_norm _ _

theorem abs_integrable (v : E n) : Integrable (fun x => p x * |⟪x-b,v⟫|) := by
  apply (h.linear v).abs.congr
  exact ae_of_all _ fun x => by simp [abs_mul,abs_of_pos (h.positive x)]

set_option maxHeartbeats 500000 in
theorem first_moment (v : E n) : ‖A v‖ ≤ 4*thirdBound n * (∫ x, p x * |⟪x-b,v⟫|) := by
  let M := thirdBound n
  let σ := ‖A v‖
  have hM : 0 < M := thirdBound_pos n
  have hσ : 0 ≤ σ := norm_nonneg _
  have h₀ : 0 ≤ ∫ x, p x * |⟪x-b,v⟫| :=
    integral_nonneg fun x => mul_nonneg (h.positive x).le (abs_nonneg _)
  rcases hσ.eq_or_lt with he|hs
  · exact he.ge.trans (mul_nonneg (by positivity : 0 ≤ 4*M) h₀)
  have hp (x : E n) :
      (2*M*σ) * (p x * ⟪x-b,v⟫^2) ≤
        (4*M^2*σ^2) * (p x * |⟪x-b,v⟫|) + σ^3 * (p x * ‖A.inverse (x-b)‖^3) := by
    let r := |⟪x-b,v⟫|
    have hh : 2*M*σ*r^2 ≤ (4*M^2*σ^2)*r + r^3 := by
      have hr : 0 ≤ r := abs_nonneg _
      nlinarith only [mul_nonneg hr (sq_nonneg (2*M*σ-r)),pow_nonneg hr 3]
    have hu := pow_le_pow_left₀ (show 0 ≤ r from abs_nonneg _) (h.abs_dual (x-b) v) 3
    rw [mul_pow] at hu
    rw [← sq_abs]
    nlinarith only [mul_le_mul_of_nonneg_left (hh.trans (add_le_add_right hu _))
      (h.positive x).le]
  obtain ⟨hi,hj⟩ := h.third
  have h₁ := (h.abs_integrable v).const_mul (4*M^2*σ^2)
  have h₂ := hi.const_mul (σ^3)
  have h₃ := integral_mono ((h.square v).const_mul (2*M*σ)) (h₁.add h₂) hp
  simp only [Pi.add_apply] at h₃
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,integral_const_mul,h.covariance] at h₃
  apply le_of_mul_le_mul_left _ (by positivity : 0 < M*σ^2)
  nlinarith only [h₃,mul_le_mul_of_nonneg_left hj (pow_nonneg hs.le 3)]

theorem gradient_bound (hd : Differentiable ℝ D) (x : E n)
    (hx : ‖A.inverse (x-b)‖ ≤ innerSize n) :
    ‖A (gradient D x)‖ ≤ 32 * thirdBound n * 2^n := by
  let v := gradient D x
  let σ := ‖A v‖
  have hs : 0 ≤ σ := norm_nonneg _
  have he : ⟪x-b,v⟫ ≤ innerSize n * σ :=
    (h.dual _ _).trans (mul_le_mul_of_nonneg_right hx hs)
  have hle (z : E n) : p z * |⟪z-b,v⟫| ≤ 4 * (p z * Real.exp (D z / 2)) +
      (2*innerSize n*σ) * p z - p z * ⟪z-b,v⟫ := by
    have ht : ⟪v,z-x⟫ ≤ D z-D x := supporting h.convex hd x z
    rw [real_inner_comm,show z-x = (z-b)-(x-b) by abel,inner_sub_left] at ht
    have ha : |⟪z-b,v⟫| ≤ 4 * Real.exp (D z / 2) + 2*innerSize n*σ - ⟪z-b,v⟫ := by
      rw [abs_le]
      constructor <;> linarith [h.nonneg x,h.nonneg z,Real.add_one_le_exp (D z / 2),
        mul_nonneg (innerSize_pos n).le hs]
    nlinarith only [mul_le_mul_of_nonneg_left ha (h.positive z).le]
  obtain ⟨hi,hj⟩ := h.tail
  have h₁ := hi.const_mul 4
  have h₂ := h.integrable.const_mul (2*innerSize n*σ)
  have h₃ := integral_mono (h.abs_integrable v) ((h₁.add h₂).sub (h.linear v)) hle
  simp only [Pi.add_apply,Pi.sub_apply] at h₃
  rw [integral_sub _ (h.linear v),integral_add h₁ h₂,integral_const_mul,integral_const_mul,
    h.mass,h.center v,mul_one,sub_zero] at h₃
  · have h₄ := (h.first_moment v).trans
      (mul_le_mul_of_nonneg_left h₃ (mul_nonneg (by norm_num) (thirdBound_pos n).le))
    have he' : thirdBound n * innerSize n = 1/16 := by
      unfold innerSize
      have := thirdBound_pos n
      field_simp
    nlinarith only [h₄,congrArg (· * σ) he',
      mul_le_mul_of_nonneg_left hj (thirdBound_pos n).le]
  exact h₁.add h₂

theorem inner_bound (hd : Differentiable ℝ D) (x : E n)
    (hx : ‖A.inverse (x-b)‖ ≤ innerSize n) : D x ≤ height n := by
  have ht := supporting h.convex hd x y
  rw [real_inner_comm,← neg_sub x y,inner_neg_left,h.zero] at ht
  have hv : ‖A.inverse (x-y)‖ ≤ innerSize n + width n := by
    rw [show x-y = (x-b)-(y-b) by abel,map_sub]
    exact (norm_sub_le _ _).trans (add_le_add hx (h.unit_bound y (h.zero.le.trans zero_le_one)))
  exact (show D x ≤ ⟪x-y,gradient D x⟫ by linarith).trans
    ((h.dual _ _).trans (mul_le_mul hv (h.gradient_bound hd x hx) (norm_nonneg _)
      (add_nonneg (innerSize_pos n).le (width_pos n).le)))

end Depth
end Dar.Gibbs
