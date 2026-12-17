module

public import Dar.Envelope

@[expose] public section

/-!
# The scalar estimate from the first variation

For a normalized minimizing pair, let z denote T/s, let H be the sum of
the two contact masses, and let u denote XY/(|K| |L|). The argument
applies to densities, projections and faces. It uses only the numerical
Euler–Lagrange identities and nonnegativity of the contact masses.
For densities we also derive the product bound from the additive
Brunn–Minkowski bound, using the envelope at m = min X Y.
-/

namespace Dar

/-- Use the weights ρ/a and δ/a, then raise the resulting inequality to a. -/
private theorem scalar_amgm {a ρ δ z H : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ : 0 < δ) (hsum : ρ + δ = a) (hz : 0 ≤ z) (hH : 0 ≤ H) :
    (z / ρ) ^ ρ * H ^ δ ≤ ((z + δ * H) / a) ^ a := by
  have hw : ρ / a + δ / a = 1 := by rw [← add_div, hsum, div_self ha.ne']
  have h := Real.geom_mean_le_arith_mean2_weighted (div_pos hρ ha).le (div_pos hδ ha).le
    (div_nonneg hz hρ.le) hH hw
  have he : ρ / a * (z / ρ) + δ / a * H = (z + δ * H) / a := by
    field_simp
  rw [he] at h
  have hp := Real.rpow_le_rpow (by positivity) h ha.le
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (div_nonneg hz hρ.le), ← Real.rpow_mul hH,
    div_mul_cancel₀ _ ha.ne', div_mul_cancel₀ _ ha.ne'] at hp
  exact hp

/-- The multiplied Euler–Lagrange identity gives the scalar estimate. -/
theorem scalar_bound {a z H u : ℝ} (ha : 1 / 2 < a) (hb : a < 1)
    (hz : 0 < z) (hH : 0 ≤ H) (h : z * (z + (2 * a - 1) * H) ≤ u * a ^ 2) :
    z * H ^ (2 * a - 1) ≤ (a ^ a * (1 - a) ^ (1 - a)) * u ^ a := by
  have ha₀ : 0 < a := by linarith
  let ρ := 1 - a
  let δ := 2 * a - 1
  have hρ : 0 < ρ := sub_pos.mpr hb
  have hδ : 0 < δ := by unfold δ; linarith
  have hmean := scalar_amgm ha₀ hρ hδ (by unfold ρ δ; ring) hz.le hH
  have hzu : z * ((z + δ * H) / a) ≤ a * u := by
    rw [← mul_div_assoc, div_le_iff₀ ha₀]
    exact h.trans_eq (by ring)
  have hu : 0 ≤ u := nonneg_of_mul_nonneg_right (le_trans (by positivity) hzu) ha₀
  have hcancel : ρ ^ ρ * (z / ρ) ^ ρ = z ^ ρ := by
    rw [Real.div_rpow hz.le hρ.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hρ _).ne']
  calc
    z * H ^ δ = (ρ ^ ρ * z ^ a) * ((z / ρ) ^ ρ * H ^ δ) := by
      rw [← mul_assoc, mul_right_comm (ρ ^ ρ) (z ^ a), hcancel, ← Real.rpow_add hz,
        show ρ + a = 1 from sub_add_cancel 1 a, Real.rpow_one]
    _ ≤ (ρ ^ ρ * z ^ a) * ((z + δ * H) / a) ^ a :=
      mul_le_mul_of_nonneg_left hmean (by positivity)
    _ = ρ ^ ρ * (z * ((z + δ * H) / a)) ^ a := by
      rw [mul_assoc, Real.mul_rpow hz.le (by positivity)]
    _ ≤ ρ ^ ρ * (a * u) ^ a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hzu ha₀.le) (by positivity)
    _ = (a ^ a * ρ ^ ρ) * u ^ a := by rw [Real.mul_rpow ha₀.le hu]; ring

/-- Multiplying the two first-variation identities leaves the nonnegative
remainder (2a − 1)² μν. Here A and B denote the volumes of the two bodies. -/
theorem scalar_of_variation {a A B X Y T s H μ ν : ℝ}
    (ha : 1 / 2 < a) (hb : a < 1) (hA : 0 < A) (hB : 0 < B)
    (hT : 0 < T) (hs : 0 < s) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hH : H = μ + ν)
    (hX : X / (A / a) - (2 * a - 1) * μ = T / s)
    (hY : Y / (B / a) - (2 * a - 1) * ν = T / s) :
    T / s * H ^ (2 * a - 1) ≤ (a ^ a * (1 - a) ^ (1 - a)) * (X * Y / (A * B)) ^ a := by
  have ha₀ : 0 < a := by linarith
  apply scalar_bound ha hb (div_pos hT hs) (by rw [hH]; positivity)
  calc
    _ ≤ T / s * (T / s + (2 * a - 1) * H) + (2 * a - 1) ^ 2 * μ * ν :=
      le_add_of_nonneg_right (by positivity)
    _ = (T / s + (2 * a - 1) * μ) * (T / s + (2 * a - 1) * ν) := by rw [hH]; ring
    _ = X / (A / a) * (Y / (B / a)) := by rw [← sub_eq_iff_eq_add.mp hX, ← sub_eq_iff_eq_add.mp hY]
    _ = X * Y / (A * B) * a ^ 2 := by field_simp

/-- The arithmetic mean in the envelope reduces to the sum of the two
density roots when the overlap parameter is the smaller density. -/
theorem density_product {j : ℕ} {a X Y T : ℝ} (hj : 0 < j)
    (ha : 1 / 2 < a) (hb : a < 1) (hX : 0 < X) (hY : 0 < Y) (hT : 0 ≤ T)
    (hdens : X ^ ((j : ℝ)⁻¹) + Y ^ ((j : ℝ)⁻¹) ≤ T ^ ((j : ℝ)⁻¹)) :
    (X * Y) ^ a ≤ (a ^ a * (1 - a) ^ (1 - a)) ^ j * T * (min X Y) ^ (2 * a - 1) := by
  have hmin := dar_volume_iff_product hj (lt_min hX hY) (min_le_left X Y) (min_le_right X Y) hT
  refine hmin.mp ?_ a ha hb
  rw [Real.mul_rpow hX.le hY.le]
  rcases le_total X Y with h | h
  · rw [min_eq_left h, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hX _).ne']
    exact hdens
  · rw [min_eq_right h, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hY _).ne', add_comm]
    exact hdens

/-- Ordered form of the density estimate, starting with the jth power
of the sum of the roots. The factor c^j multiplies T. -/
theorem density_product_of_le {j : ℕ} {a X Y T : ℝ} (hj : 0 < j)
    (ha : 1 / 2 < a) (hb : a < 1) (hY : 0 < Y) (hYX : Y ≤ X)
    (hdens : (X ^ ((j : ℝ)⁻¹) + Y ^ ((j : ℝ)⁻¹)) ^ j ≤ T) :
    (X * Y) ^ a ≤ (a ^ a * (1 - a) ^ (1 - a)) ^ j * T * Y ^ (2 * a - 1) := by
  have hX := hY.trans_le hYX
  have hT : 0 ≤ T := le_trans (by positivity) hdens
  have hroot := Real.rpow_le_rpow (by positivity) hdens (by positivity : 0 ≤ (j : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity) hj.ne'] at hroot
  simpa only [min_eq_right hYX] using density_product hj ha hb hX hY hT hroot

end Dar
