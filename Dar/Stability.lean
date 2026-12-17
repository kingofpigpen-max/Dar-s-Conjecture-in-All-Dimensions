module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Quantitative consequences of Dar's inequality

All volumes in the hypotheses are scalars. For bodies X and Y of volume
one, let s be the nth root of their maximum overlap, A = 2 (1 - s^n)
their relative asymmetry and D the nth root of the volume of X + Y.
The hypothesis hDar is Dar's inequality for X and Y. The hypothesis hBM
is Brunn–Minkowski applied to (a - b)X + b(X + Y), with a ≥ b > 0.

The Wulff estimate uses the upper bound on D^n furnished by the mixed
volume expansion and Aleksandrov–Fenchel. Its tangent estimate is proved
below by induction, without differentiation.
-/

namespace Dar

/-- Bernoulli's inequality on the unit interval, with the dimension explicit. -/
theorem one_sub_pow_le_dim {s : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) (n : ℕ) :
    1 - s ^ n ≤ (n : ℝ) * (1 - s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      1 - s ^ (n + 1) = 1 - s + s * (1 - s ^ n) := by rw [pow_succ]; ring
      _ ≤ 1 - s + s * ((n : ℝ) * (1 - s)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ih hs)
      _ ≤ 1 - s + 1 * ((n : ℝ) * (1 - s)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hs₁
          (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hs₁)))
      _ = ((n + 1 : ℕ) : ℝ) * (1 - s) := by rw [Nat.cast_succ]; ring

/-- Comparison of the squared relative asymmetry with the overlap deficit. -/
theorem asymmetry_sq_le_gap {n : ℕ} (hn : 0 < n) {s A : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hA : A = 2 * (1 - s ^ n)) :
    A ^ 2 / (4 * (n : ℝ) ^ 2) ≤ (1 - s) ^ 2 / s := by
  have hA₀ : 0 ≤ A := by
    rw [hA]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (pow_le_one₀ hs.le hs₁))
  have hA₁ : A ≤ 2 * ((n : ℝ) * (1 - s)) := by
    rw [hA]
    exact mul_le_mul_of_nonneg_left (one_sub_pow_le_dim hs.le hs₁ n) (by norm_num)
  calc
    A ^ 2 / (4 * (n : ℝ) ^ 2) ≤ (1 - s) ^ 2 := by
      apply (div_le_iff₀ (by positivity : 0 < 4 * (n : ℝ) ^ 2)).mpr
      exact (pow_le_pow_left₀ hA₀ hA₁ 2).trans_eq (by ring)
    _ ≤ (1 - s) ^ 2 / s := by
      apply (le_div_iff₀ hs).mpr
      simpa using mul_le_mul_of_nonneg_left hs₁ (sq_nonneg (1 - s))

/-- The surplus over 2 in the equal-volume inequality. -/
theorem gap_le_sum_excess {s D : ℝ} (hs : 0 < s) (hDar : s + 1 / s ≤ D) :
    (1 - s) ^ 2 / s ≤ D - 2 := by
  calc
    (1 - s) ^ 2 / s = s + 1 / s - 2 := by field_simp; ring
    _ ≤ D - 2 := sub_le_sub_right hDar _

/-- Here d is the nth root of the volume of aX + bY and σ is the ratio
of the larger volume to the smaller one. The conclusion gives both
inequalities in the quantitative Brunn–Minkowski estimate. -/
theorem stability {n : ℕ} (hn : 0 < n) {s A D a b d σ : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hA : A = 2 * (1 - s ^ n))
    (hb : 0 < b) (hab : b ≤ a) (hσ : σ = a ^ n / b ^ n)
    (hDar : s + 1 / s ≤ D) (hBM : a - b + b * D ≤ d) :
    (1 - s) ^ 2 / (s * (1 + σ ^ ((n : ℝ)⁻¹))) ≤ d / (a + b) - 1 ∧
    A ^ 2 / (4 * (n : ℝ) ^ 2 * (1 + σ ^ ((n : ℝ)⁻¹))) ≤
      (1 - s) ^ 2 / (s * (1 + σ ^ ((n : ℝ)⁻¹))) := by
  have ha := hb.trans_le hab
  have hr : σ ^ ((n : ℝ)⁻¹) = a / b := by
    rw [hσ, ← div_pow, Real.pow_rpow_inv_natCast (by positivity : 0 ≤ a / b) hn.ne']
  rw [hr, ← div_div, ← div_div]
  constructor
  · apply (div_le_iff₀ (by positivity : 0 < 1 + a / b)).mpr
    calc
      (1 - s) ^ 2 / s ≤ D - 2 := gap_le_sum_excess hs hDar
      _ ≤ (d - (a + b)) / b := by
        apply (le_div_iff₀ hb).mpr
        linarith
      _ = (d / (a + b) - 1) * (1 + a / b) := by
        have hpos : 0 < a + b := by positivity
        field_simp
        ring
  · exact div_le_div_of_nonneg_right (asymmetry_sq_le_gap hn hs hs₁ hA) (by positivity)

/-- Squared Figalli–Maggi–Pratelli estimate, with constant 8 n². -/
theorem stability_fmp_sq {n : ℕ} (hn : 0 < n) {s A D a b d σ : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hA : A = 2 * (1 - s ^ n))
    (hb : 0 < b) (hab : b ≤ a) (hσ : σ = a ^ n / b ^ n)
    (hDar : s + 1 / s ≤ D) (hBM : a - b + b * D ≤ d) :
    A ^ 2 ≤ 8 * (n : ℝ) ^ 2 * (d / (a + b) - 1) * σ ^ ((n : ℝ)⁻¹) := by
  obtain ⟨h₁, h₂⟩ := stability hn hs hs₁ hA hb hab hσ hDar hBM
  have hr : 1 ≤ σ ^ ((n : ℝ)⁻¹) := by
    have ha := hb.trans_le hab
    rw [hσ, ← div_pow, Real.pow_rpow_inv_natCast (by positivity : 0 ≤ a / b) hn.ne']
    exact (one_le_div hb).mpr hab
  have hpos : 0 < 1 + σ ^ ((n : ℝ)⁻¹) := by linarith
  have hβ : 0 ≤ d / (a + b) - 1 :=
    (div_nonneg (sq_nonneg _) (mul_pos hs hpos).le).trans h₁
  calc
    A ^ 2 ≤ (d / (a + b) - 1) * (4 * (n : ℝ) ^ 2 * (1 + σ ^ ((n : ℝ)⁻¹))) :=
      (div_le_iff₀ (by positivity)).mp (h₂.trans h₁)
    _ ≤ (d / (a + b) - 1) * (4 * (n : ℝ) ^ 2 * (2 * σ ^ ((n : ℝ)⁻¹))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hβ
    _ = _ := by ring

/-- The Figalli–Maggi–Pratelli estimate with the square root displayed. -/
theorem stability_fmp {n : ℕ} (hn : 0 < n) {s A D a b d σ : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hA : A = 2 * (1 - s ^ n))
    (hb : 0 < b) (hab : b ≤ a) (hσ : σ = a ^ n / b ^ n)
    (hDar : s + 1 / s ≤ D) (hBM : a - b + b * D ≤ d) :
    A ≤ 2 * Real.sqrt 2 * (n : ℝ) * Real.sqrt ((d / (a + b) - 1) * σ ^ ((n : ℝ)⁻¹)) := by
  have h := stability_fmp_sq hn hs hs₁ hA hb hab hσ hDar hBM
  rw [mul_assoc (8 * (n : ℝ) ^ 2)] at h
  have hprod := nonneg_of_mul_nonneg_right ((sq_nonneg A).trans h) (by positivity)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hprod, Real.sq_sqrt (by norm_num)]
  norm_num
  exact h

/-- For a weighted sum of unit-volume bodies the smaller weight is
min t (1 - t). The conclusion also holds at both endpoints. -/
theorem stability_weighted {n : ℕ} (hn : 0 < n) {s A D t d : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hA : A = 2 * (1 - s ^ n))
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hDar : s + 1 / s ≤ D)
    (hBM : 1 - 2 * min t (1 - t) + min t (1 - t) * D ≤ d) :
    min t (1 - t) * (A ^ 2 / (4 * (n : ℝ) ^ 2)) ≤ d - 1 := by
  have hm : 0 ≤ min t (1 - t) := le_min ht (sub_nonneg.mpr ht₁)
  calc
    _ ≤ min t (1 - t) * (D - 2) := mul_le_mul_of_nonneg_left
      ((asymmetry_sq_le_gap hn hs hs₁ hA).trans (gap_le_sum_excess hs hDar)) hm
    _ ≤ d - 1 := by linarith

/-! ## The anisotropic perimeter -/

-- Consecutive ratios of the normalized mixed volumes are nonincreasing.
private theorem mixed_term_le {n : ℕ} {v : ℕ → ℝ}
    (h₀ : v 0 = 1) (hv : ∀ i ≤ n, 0 < v i)
    (hAF : ∀ i, i + 2 ≤ n → v i * v (i + 2) ≤ v (i + 1) ^ 2)
    (i : ℕ) (hi : i ≤ n) : v i ≤ v 1 ^ i := by
  have hstep (k : ℕ) (hk : k + 1 ≤ n) : v (k + 1) ≤ v 1 * v k := by
    induction k with
    | zero => simp [h₀]
    | succ k ih =>
      have hk₁ := Nat.le_of_succ_le hk
      apply le_of_mul_le_mul_left _ (hv k (Nat.le_of_succ_le hk₁))
      calc
        v k * v (k + 1 + 1) ≤ v (k + 1) ^ 2 := hAF k hk
        _ ≤ v 1 * v k * v (k + 1) := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (ih hk₁) (hv (k + 1) hk₁).le
        _ = _ := by ring
  induction i with
  | zero => simp [h₀]
  | succ i ih =>
    rw [pow_succ']
    exact (hstep i hi).trans (mul_le_mul_of_nonneg_left
      (ih (Nat.le_of_succ_le hi)) (hv 1 ((Nat.succ_pos i).trans_le hi)).le)

/-- In the expansion of the volume of X + Y, v i is the mixed volume
with i copies of Y. The endpoint terms are one. Log concavity bounds
each intermediate term by (v 1)^i. Retaining the exact final term
gives the subtraction of (v 1)^n in the upper bound. -/
theorem mixed_volume_bounds {n : ℕ} (hn : 0 < n) {v : ℕ → ℝ} {D : ℝ}
    (h₀ : v 0 = 1) (hₙ : v n = 1) (hv : ∀ i ≤ n, 0 < v i)
    (hAF : ∀ i, i + 2 ≤ n → v i * v (i + 2) ≤ v (i + 1) ^ 2)
    (hVol : D ^ n = ∑ i ∈ Finset.range (n + 1), v i * (n.choose i : ℝ)) :
    1 ≤ v 1 ∧ D ^ n ≤ (1 + v 1) ^ n - v 1 ^ n + 1 := by
  have hpow := mixed_term_le h₀ hv hAF
  constructor
  · apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 1) (hv 1 hn).le hn.ne').mp
    rw [one_pow, ← hₙ]
    exact hpow n le_rfl
  · have hb : (1 + v 1) ^ n =
        (∑ i ∈ Finset.range n, v 1 ^ i * (n.choose i : ℝ)) + v 1 ^ n := by
      rw [add_comm, add_pow, Finset.sum_range_succ]
      simp
    rw [hVol, Finset.sum_range_succ, hₙ, hb]
    simp only [Nat.choose_self, Nat.cast_one, mul_one, add_sub_cancel_right]
    exact add_le_add (Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (hpow i (Finset.mem_range.mp hi).le)
        (Nat.cast_nonneg _)) le_rfl

-- Midpoint convexity of the kth power between 1 and q.
private theorem midpoint_pow_bound {q t : ℝ} (hq : 1 ≤ q)
    (ht₀ : 0 ≤ t) (ht : t ≤ 1 + q) (k : ℕ) :
    2 * t ^ k ≤ 2 ^ k * (q ^ k + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h₁ : 0 ≤ (q ^ k - 1) * (q - 1) :=
      mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hq)) (sub_nonneg.mpr hq)
    calc
      2 * t ^ (k + 1) = 2 * t ^ k * t := by rw [pow_succ, mul_assoc]
      _ ≤ 2 ^ k * (q ^ k + 1) * (1 + q) :=
        mul_le_mul ih ht ht₀ ((by positivity : 0 ≤ 2 * t ^ k).trans ih)
      _ ≤ 2 ^ (k + 1) * (q ^ (k + 1) + 1) := by
        rw [pow_succ, pow_succ]
        linarith only [mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ k) h₁]

-- The difference of powers is estimated simultaneously in every degree.
private theorem power_gap_bound {q t c : ℝ} (hq : 1 ≤ q)
    (hc : 0 ≤ c) (ht₀ : 0 ≤ t) (ht : 1 + q - t = c * (q - 1)) (k : ℕ) :
    2 * ((1 + q) ^ k - t ^ k) ≤ c * 2 ^ k * (q ^ k - 1) := by
  have hcx : 0 ≤ c * (q - 1) := mul_nonneg hc (sub_nonneg.mpr hq)
  have ht₁ : t ≤ 1 + q := sub_nonneg.mp (ht.symm ▸ hcx)
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      2 * ((1 + q) ^ (k + 1) - t ^ (k + 1)) =
          (1 + q) * (2 * ((1 + q) ^ k - t ^ k)) + c * (q - 1) * (2 * t ^ k) := by
        rw [← ht, pow_succ, pow_succ]
        ring
      _ ≤ (1 + q) * (c * 2 ^ k * (q ^ k - 1)) +
          c * (q - 1) * (2 ^ k * (q ^ k + 1)) :=
        add_le_add (mul_le_mul_of_nonneg_left ih (by linarith only [hq]))
          (mul_le_mul_of_nonneg_left (midpoint_pow_bound hq ht₀ ht₁ k) hcx)
      _ = c * 2 ^ (k + 1) * (q ^ (k + 1) - 1) := by
        rw [pow_succ, pow_succ]
        ring

private theorem wulff_slope_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < 1 - 2 / (2 : ℝ) ^ n := by
  apply sub_pos.mpr
  apply (div_lt_one (by positivity : 0 < (2 : ℝ) ^ n)).mpr
  simpa only [pow_one] using pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2)
    (show 1 < n from hn)

/-- The tangent inequality in the Wulff estimate, raised to the nth power.
The coefficient 2 / 2^n is 2^(1-n). -/
theorem wulff_tangent {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq : 1 ≤ q) :
    (1 + q) ^ n - q ^ n + 1 ≤ (2 + (1 - 2 / 2 ^ n) * (q - 1)) ^ n := by
  let t := 2 + (1 - 2 / (2 : ℝ) ^ n) * (q - 1)
  have ht₀ : 0 ≤ t := add_nonneg (by norm_num)
    (mul_nonneg (wulff_slope_pos hn).le (sub_nonneg.mpr hq))
  have h := power_gap_bound hq (by positivity : 0 ≤ 2 / (2 : ℝ) ^ n) ht₀
    (by dsimp [t]; ring) n
  rw [div_mul_cancel₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0)] at h
  change _ ≤ t ^ n
  linarith only [h]

/-- For X and Y of volume one, q is V(X[n-1],Y), or equivalently
the anisotropic perimeter divided by its Wulff lower bound. Here hMixed
is the mixed volume upper estimate for the volume of X + Y. -/
theorem stability_wulff {n : ℕ} (hn : 2 ≤ n) {s A D q : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hA : A = 2 * (1 - s ^ n))
    (hDar : s + 1 / s ≤ D) (hq : 1 ≤ q)
    (hMixed : D ^ n ≤ (1 + q) ^ n - q ^ n + 1) :
    (1 - s) ^ 2 / (s * (1 - 2 / 2 ^ n)) ≤ q - 1 ∧
    A ^ 2 / (4 * (n : ℝ) ^ 2 * (1 - 2 / 2 ^ n)) ≤
      (1 - s) ^ 2 / (s * (1 - 2 / 2 ^ n)) := by
  have hn₀ : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) hn
  have hD : 0 ≤ D := (by positivity : 0 ≤ s + 1 / s).trans hDar
  have hc := wulff_slope_pos hn
  have ht : 0 ≤ 2 + (1 - 2 / (2 : ℝ) ^ n) * (q - 1) :=
    add_nonneg (by norm_num) (mul_nonneg hc.le (sub_nonneg.mpr hq))
  have hbound := (pow_le_pow_iff_left₀ hD ht hn₀.ne').mp (hMixed.trans (wulff_tangent hn hq))
  rw [← div_div, ← div_div]
  constructor
  · apply (div_le_iff₀ hc).mpr
    exact (gap_le_sum_excess hs hDar).trans (by linarith only [hbound])
  · exact div_le_div_of_nonneg_right (asymmetry_sq_le_gap hn₀ hs hs₁ hA) hc.le

/-- The quantitative Wulff inequality directly from equal-volume Dar,
the normalized mixed volume polynomial, and its positive log-concave
coefficient sequence after removal of the binomial factors. -/
theorem stability_wulff_of_mixed_volumes {n : ℕ} (hn : 2 ≤ n)
    {s A D : ℝ} {v : ℕ → ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (hA : A = 2 * (1 - s ^ n)) (hDar : s + 1 / s ≤ D)
    (h₀ : v 0 = 1) (hₙ : v n = 1) (hv : ∀ i ≤ n, 0 < v i)
    (hAF : ∀ i, i + 2 ≤ n → v i * v (i + 2) ≤ v (i + 1) ^ 2)
    (hVol : D ^ n = ∑ i ∈ Finset.range (n + 1), v i * (n.choose i : ℝ)) :
    A ^ 2 / (4 * (n : ℝ) ^ 2 * (1 - 2 / 2 ^ n)) ≤ v 1 - 1 := by
  obtain ⟨hq, hMixed⟩ := mixed_volume_bounds (lt_of_lt_of_le (by decide : 0 < 2) hn)
    h₀ hₙ hv hAF hVol
  obtain ⟨h₁, h₂⟩ := stability_wulff hn hs hs₁ hA hDar hq hMixed
  exact h₂.trans h₁

end Dar
