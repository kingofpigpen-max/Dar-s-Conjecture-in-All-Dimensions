module

public import Dar.PrekopaMultiply

@[expose] public section

/-!
# A twice differentiable log-concave cutoff

The profile [1 − (1−x)₊³]₊³ is zero to second order for x ≤ 0
and identically one for x ≥ 1. Its inner factor is concave, giving
the sign of the second logarithmic derivative.
-/

open Set Filter Topology

namespace Dar.Prekopa.Plateau

private theorem power_deriv (m : ℕ) (hm : 2 ≤ m) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (max s 0)^m) (m*(max t 0)^(m-1)) t := by
  rcases lt_trichotomy t 0 with h|h|h
  · rw [max_eq_right h.le,zero_pow (show m-1 ≠ 0 by omega),mul_zero]
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with u hu
    rw [max_eq_right hu.le,zero_pow (by omega : m ≠ 0)]
  · subst t
    rw [max_self,zero_pow (show m-1 ≠ 0 by omega),mul_zero]
    have hp : HasDerivAt (fun s : ℝ => s^m) 0 0 := by
      simpa only [zero_pow (show m-1 ≠ 0 by omega),mul_zero] using hasDerivAt_pow m (0:ℝ)
    have hl : HasDerivWithinAt (fun s : ℝ => (max s 0)^m) 0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr
      · intro u hu
        rw [max_eq_right hu,zero_pow (by omega : m ≠ 0)]
      · rw [max_self,zero_pow (by omega : m ≠ 0)]
    have hr : HasDerivWithinAt (fun s : ℝ => (max s 0)^m) 0 (Ici 0) 0 := by
      apply hp.hasDerivWithinAt.congr
      · intro u hu; rw [max_eq_left hu]
      · rw [max_self]
    simpa using hl.union hr
  · rw [max_eq_left h.le]
    apply (hasDerivAt_pow m t).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with u hu
    rw [max_eq_left hu.le]

noncomputable def cube (t : ℝ) := (max t 0)^3
noncomputable def cubeD (t : ℝ) := 3*(max t 0)^2
noncomputable def cubeH (t : ℝ) := 6*max t 0
noncomputable def base (t : ℝ) := 1-cube (1-t)
noncomputable def value (t : ℝ) := cube (base t)
noncomputable def slope (t : ℝ) := cubeD (base t) * cubeD (1-t)
noncomputable def accel (t : ℝ) := cubeH (base t) * (cubeD (1-t))^2 - cubeD (base t)*cubeH (1-t)

theorem cube_deriv (t : ℝ) : HasDerivAt cube (cubeD t) t := by
  simpa [cubeD] using! power_deriv 3 (by norm_num) t

theorem cubeD_deriv (t : ℝ) : HasDerivAt cubeD (cubeH t) t := by
  have h := (power_deriv 2 le_rfl t).const_mul 3
  norm_num at h
  unfold cubeD cubeH
  convert h using 1
  ring

theorem base_deriv (t : ℝ) : HasDerivAt base (cubeD (1-t)) t := by
  simpa using! ((cube_deriv (1-t)).comp t ((hasDerivAt_id' t).const_sub 1)).const_sub 1

theorem value_deriv (t : ℝ) : HasDerivAt value (slope t) t :=
  (cube_deriv (base t)).comp t (base_deriv t)

theorem slope_deriv (t : ℝ) : HasDerivAt slope (accel t) t := by
  unfold slope accel
  convert ((cubeD_deriv (base t)).comp t (base_deriv t)).fun_mul
    ((cubeD_deriv (1-t)).comp t ((hasDerivAt_id' t).const_sub 1)) using 1
  · rfl
  change _ = cubeH (base t) * cubeD (1-t) * cubeD (1-t) + cubeD (base t) * (cubeH (1-t) * (-1))
  ring

theorem cont : Continuous value := continuous_iff_continuousAt.mpr fun t =>
  (value_deriv t).continuousAt

theorem cont_slope : Continuous slope := continuous_iff_continuousAt.mpr fun t =>
  (slope_deriv t).continuousAt

theorem cont_accel : Continuous accel := by
  unfold accel cubeH cubeD base cube
  fun_prop

theorem zero {t : ℝ} (ht : t ≤ 0) : value t = 0 ∧ slope t = 0 ∧ accel t = 0 := by
  have hb : base t ≤ 0 := by
    exact sub_nonpos.mpr (one_le_pow₀ (le_max_of_le_left (by linarith)))
  simp [value,slope,accel,cube,cubeD,cubeH,max_eq_right hb]

theorem pos {t : ℝ} (ht : 0 < t) : 0 < value t := by
  have hl : max (1-t) 0 < 1 := max_lt (by linarith) one_pos
  have hb : 0 < base t := sub_pos.mpr (pow_lt_one₀ (le_max_right _ _) hl (by norm_num))
  exact pow_pos (lt_max_of_lt_left hb) _

theorem le_one (t : ℝ) : value t ≤ 1 := by
  have hb : base t ≤ 1 := sub_le_self _ (pow_nonneg (le_max_right _ _) _)
  exact pow_le_one₀ (le_max_right _ _) (max_le hb zero_le_one)

theorem one {t : ℝ} (ht : 1 ≤ t) : value t = 1 := by
  simp [value,base,cube,max_eq_right (sub_nonpos.mpr ht)]

theorem log_concave (t : ℝ) : value t * accel t ≤ slope t ^ 2 := by
  let x := max (base t) 0
  let y := max (1-t) 0
  have hx : 0 ≤ x := le_max_right _ _
  have hy : 0 ≤ y := le_max_right _ _
  change x^3 * (6*x * (3*y^2)^2 - 3*x^2 * (6*y)) ≤ (3*x^2 * (3*y^2))^2
  apply sub_nonneg.mp
  rw [show (3*x^2 * (3*y^2))^2 - x^3 * (6*x * (3*y^2)^2 - 3*x^2 * (6*y)) =
    27*x^4*y^4 + 18*x^5*y by ring]
  positivity

end Dar.Prekopa.Plateau
