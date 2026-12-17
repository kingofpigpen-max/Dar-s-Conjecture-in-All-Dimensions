module

public import Dar.GibbsDeriv
public import Dar.GibbsNormalization
public import Dar.GibbsInclusion

@[expose] public section

/-!
# Relative derivative bounds in covariance coordinates

Each of the three factors in the derivative of covariance is controlled
by duality in the covariance metric. Only a dimension-dependent third
moment is needed after this change of coordinates.
-/

open Module Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace Dar.Gibbs
open Competitor

variable {n : ℕ} {F : E n → ℝ} {h c : ℝ}

theorem exists_minimizer (hF : Continuous F) (hc : 0 < c)
    (hl : ∀ x, c * ‖x‖^2 ≤ F x) (u : E n) :
    ∃ y, ∀ x, F y - ⟪u,y⟫ ≤ F x - ⟪u,x⟫ := by
  let R := 1 + (‖u‖ + |F 0|)/c
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hz : (0:E n) ∈ closedBall 0 R := mem_closedBall_self (zero_le_one.trans hR)
  obtain ⟨y,_,hy⟩ := (isCompact_closedBall _ _).exists_isMinOn
    (f := fun z => F z - ⟪u,z⟫) ⟨_,hz⟩ (by fun_prop)
  refine ⟨y,fun x => ?_⟩
  by_cases hx : x ∈ closedBall 0 R
  · exact hy hx
  refine (hy hz).trans ?_
  rw [mem_closedBall,dist_zero_right,not_le] at hx
  simp only [inner_zero_right,sub_zero]
  have h₁ : ‖u‖ + |F 0| ≤ c * ‖x‖ := by
    rw [mul_comm,←div_le_iff₀ hc]
    exact (le_add_of_nonneg_left zero_le_one).trans hx.le
  have h₂ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg x)
  have h₃ := le_mul_of_one_le_right (abs_nonneg (F 0)) (hR.trans hx.le)
  nlinarith only [h₂,h₃,hl x,le_abs_self (F 0),real_inner_le_norm u x]

theorem Depth.triple {p D : E n → ℝ} {b y : E n} {A : E n →L[ℝ] E n}
    (d : Depth p D b y A) (η x y : E n) :
    |∫ z, p z * (⟪z-b,η⟫ * (⟪z-b,x⟫ * ⟪z-b,y⟫))| ≤
      thirdBound n * ‖A η‖ * ‖A x‖ * ‖A y‖ := by
  let C := ‖A η‖ * ‖A x‖ * ‖A y‖
  have hC : 0 ≤ C := by unfold C; positivity
  have he (z) : ‖p z * (⟪z-b,η⟫ * (⟪z-b,x⟫ * ⟪z-b,y⟫))‖ ≤
      p z * ‖A.inverse (z-b)‖^3 * C := by
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_pos (d.positive z),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (d.positive z).le
    refine (mul_le_mul (d.abs_dual (z-b) η)
      (mul_le_mul (d.abs_dual (z-b) x) (d.abs_dual (z-b) y)
        (abs_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq ?_
    unfold C
    ring
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (d.third.1.mul_const C) (ae_of_all _ he)).trans ?_
  rw [integral_mul_const]
  exact (mul_le_mul_of_nonneg_right d.third.2 hC).trans_eq (by unfold C; ring)

variable [NeZero n] (hF : Continuous F) (hh : 0 < h) (hc : 0 < c)
    (hl : ∀ x, c * ‖x‖^2 ≤ F x) (hC : ConvexOn ℝ univ F)

include hF hh hc hl hC

theorem covariance_bound (u η x y : E n) :
    |⟪fderiv ℝ (covariance F h) u η x,y⟫| ≤
      h⁻¹ * thirdBound n * ‖root (covariance F h u) η‖ *
        ‖root (covariance F h u) x‖ * ‖root (covariance F h u) y‖ := by
  obtain ⟨z,hz⟩ := exists_minimizer hF hc hl u
  have d := depth hF hh hc hl hC u z hz
  rw [covariance_deriv hF hh hc hl,abs_mul,abs_of_pos (inv_pos.mpr hh)]
  exact (mul_le_mul_of_nonneg_left (d.triple η x y) (inv_nonneg.mpr hh.le)).trans_eq (by ring)

theorem root_deriv_bound (u η z : E n) :
    ‖(root (covariance F h u)).inverse (fderiv ℝ (fun i => root (covariance F h i)) u η z)‖ ≤
      n * (h⁻¹ * thirdBound n * ‖root (covariance F h u) η‖) * ‖z‖ := by
  have := thirdBound_pos n
  exact deriv_bound (covariance_smooth hF hh hc hl) (covariance_pos hF hh hc hl)
    (covariance_invertible hF hh hc hl)
    (mul_nonneg (mul_nonneg (inv_nonneg.mpr hh.le) this.le) (norm_nonneg _))
    (covariance_bound hF hh hc hl hC u η) z

end Dar.Gibbs
