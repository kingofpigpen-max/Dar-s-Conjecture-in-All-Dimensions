module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The planar step in Dar's inequality

This is the numerical step. In Dar.PlanarGeometry the area estimate
comes from two (possibly distinct) translating vectors and uses I = M.
Dar.PlanarBase provides the mixed area expansion and relative Bonnesen
inequality for the actual sets.
-/

namespace Dar

/-- Xi's choice of parameter for the relative Bonnesen inequality. -/
theorem planar_mixed_area {r R w A B I V : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (hR : 1 < R)
    (hw : w = r * (R - 1) / (1 - r))
    (hI : 0 < I) (hIA : I ≤ A) (hIB : I ≤ B)
    (harea : A + 2 * w * V + w ^ 2 * B ≤ (R + w) ^ 2 * I)
    (hbon : ∀ s : ℝ, r ≤ s → s ≤ R → A / s + s * B ≤ 2 * V) :
    I + A * B / I ≤ 2 * V := by
  have hA := hI.trans_le hIA
  have hB := hI.trans_le hIB
  have hr' := sub_pos.mpr hr₁
  have hw₀ : 0 < w := hw.symm ▸ div_pos (mul_pos hr (sub_pos.mpr hR)) hr'
  have hc : 0 < R + w := by linarith
  have hc₀ : r + w = r * (R + w) := by
    rw [hw]
    field_simp
    ring
  have hbound : A + r * w * B ≤ (R + w) * I := by
    refine le_of_mul_le_mul_left ?_ hc
    calc
      (R + w) * (A + r * w * B) = (r + w) * (A / r + w * B) := by
        rw [hc₀]
        field_simp
      _ = A + w * (A / r + r * B) + w ^ 2 * B := by
        field_simp
        ring
      _ ≤ A + 2 * w * V + w ^ 2 * B := by
        linarith only [mul_le_mul_of_nonneg_left (hbon r le_rfl (hr₁.trans hR).le) hw₀.le]
      _ ≤ (R + w) ^ 2 * I := harea
      _ = (R + w) * ((R + w) * I) := by ring
  rcases le_or_gt A (R * I) with h | h
  · have hs := hbon (A / I) (hr₁.le.trans ((one_le_div hI).mpr hIA)) ((div_le_iff₀ hI).mpr h)
    calc
      I + A * B / I = A / (A / I) + (A / I) * B := by field_simp
      _ ≤ 2 * V := hs
  · have hlow : r ≤ I / B := by
      rw [le_div_iff₀ hB]
      refine le_of_mul_le_mul_left ?_ hw₀
      linarith only [h, hbound]
    have hs := hbon (I / B) hlow (((div_le_one hB).mpr hIB).trans hR.le)
    calc
      I + A * B / I = A / (I / B) + (I / B) * B := by
        field_simp
        ring
      _ ≤ 2 * V := hs

/-- The function `x + AB/x` decreases up to the geometric mean. -/
theorem planar_maximum_step {A B I M : ℝ}
    (hI : 0 < I) (hIM : I ≤ M) (hMA : M ≤ A) (hMB : M ≤ B) :
    M + A * B / M ≤ I + A * B / I := by
  have hM := hI.trans_le hIM
  have hMI := mul_le_mul hMA (hIM.trans hMB) hI.le (hM.trans_le hMA).le
  have h := mul_nonneg (sub_nonneg.mpr hIM) (sub_nonneg.mpr hMI)
  field_simp
  linarith only [h]

/-- The planar inequality in the noncontainment case. Here `d` is the
area of the Minkowski sum, and `V` denotes the mixed area. -/
theorem planar_dar {r R w A B I M V d : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (hR : 1 < R)
    (hw : w = r * (R - 1) / (1 - r))
    (hI : 0 < I) (hIM : I ≤ M) (hMA : M ≤ A) (hMB : M ≤ B)
    (hd : d = A + B + 2 * V)
    (harea : A + 2 * w * V + w ^ 2 * B ≤ (R + w) ^ 2 * I)
    (hbon : ∀ s : ℝ, r ≤ s → s ≤ R → A / s + s * B ≤ 2 * V) :
    M ^ ((2 : ℝ)⁻¹) + (A * B) ^ ((2 : ℝ)⁻¹) / M ^ ((2 : ℝ)⁻¹) ≤ d ^ ((2 : ℝ)⁻¹) := by
  have hM := hI.trans_le hIM
  have hA := hM.trans_le hMA
  have hB := hM.trans_le hMB
  have hmix := planar_mixed_area hr hr₁ hR hw hI (hIM.trans hMA) (hIM.trans hMB) harea hbon
  have hmax := (planar_maximum_step hI hIM hMA hMB).trans hmix
  have ham : 2 * √(A * B) ≤ A + B := by
    rw [Real.sqrt_mul hA.le]
    linarith only [sq_nonneg (√A - √B), Real.sq_sqrt hA.le, Real.sq_sqrt hB.le]
  rw [← one_div (2 : ℝ), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  apply Real.le_sqrt_of_sq_le
  calc
    (√M + √(A * B) / √M) ^ 2 = M + A * B / M + 2 * √(A * B) := by
      rw [add_sq, div_pow, Real.sq_sqrt hM.le, Real.sq_sqrt (mul_pos hA hB).le,
        mul_assoc, mul_div_cancel₀ _ (Real.sqrt_pos_of_pos hM).ne']
      ring
    _ ≤ d := by linarith only [hd, hmax, ham]

/-- When one translate contains the other, the maximal intersection has
the smaller area and the ordinary Brunn–Minkowski inequality suffices. -/
theorem planar_dar_containment {A B M d : ℝ}
    (hM : 0 < M) (hcontain : M = min A B)
    (hBM : A ^ ((2 : ℝ)⁻¹) + B ^ ((2 : ℝ)⁻¹) ≤ d ^ ((2 : ℝ)⁻¹)) :
    M ^ ((2 : ℝ)⁻¹) + (A * B) ^ ((2 : ℝ)⁻¹) / M ^ ((2 : ℝ)⁻¹) ≤ d ^ ((2 : ℝ)⁻¹) := by
  rw [hcontain] at hM ⊢
  have hA := hM.trans_le (min_le_left A B)
  have hB := hM.trans_le (min_le_right A B)
  have ha := Real.rpow_pos_of_pos hA ((2 : ℝ)⁻¹)
  have hb := Real.rpow_pos_of_pos hB ((2 : ℝ)⁻¹)
  rw [Real.mul_rpow hA.le hB.le]
  rcases le_total A B with h | h
  · rw [min_eq_left h, mul_div_cancel_left₀ _ ha.ne']
    exact hBM
  · rw [min_eq_right h, mul_div_cancel_right₀ _ hb.ne', add_comm]
    exact hBM

end Dar
