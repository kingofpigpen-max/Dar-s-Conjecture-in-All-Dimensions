module

public import Dar.Lower

@[expose] public section

/-!
# Rigidity under equal-fraction division

If a piece has fraction t of each original volume, write x for the
ratio of its sum volume to t times the old sum volume and y for its
maximum overlap divided by t. Minimality gives x y^δ ≥ 1. The tangent
line to the logarithm then gives x + δ y ≥ 1 + δ, strictly unless both
ratios are one. This is the weighted equality argument in Lemma 3.4.
-/

namespace Dar.Division

variable {n : ℕ} {w : ℝ} {P : Bodies n} {G : Geometry}

private theorem log_tangent {x y δ : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 0 < δ)
    (h : 1 ≤ x * y ^ δ) :
    1 + δ ≤ x + δ * y ∧ (x + δ * y ≤ 1 + δ → x = 1 ∧ y = 1) := by
  have hl := Real.log_nonneg h
  rw [Real.log_mul hx.ne' (Real.rpow_pos_of_pos hy δ).ne', Real.log_rpow hy] at hl
  have hy' := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hy) hd.le
  have hx' := Real.log_le_sub_one_of_pos hx
  refine ⟨by linarith only [hl, hx', hy'], fun he => ?_⟩
  constructor
  · by_contra hn
    linarith only [hl, hy', he, Real.log_lt_sub_one_of_pos hx hn]
  · by_contra hn
    linarith only [hl, hx', he, mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hy hn) hd]

theorem normalized_bound (hn : 1 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (G.data w).Minimizer w n P) (Q : Bodies n) {t : ℝ} (ht : 0 < t)
    (hv : Q.volumes.prodVol = t ^ 2 * P.volumes.prodVol) :
    1 ≤ Q.volumes.sumVol / (t * P.volumes.sumVol) * (Q.M / t) ^ (2*w-1) := by
  have hl := (G.best hw hw' (G.products w hw hw')).lower n hn Q
  rw [hp.attained] at hl
  change P.volumes.quotient w n ≤ Q.volumes.quotient w n at hl
  have hc : 0 < (w ^ w * (1 - w) ^ (1 - w)) ^ n := by
    have h₀ : 0 < w := by linarith
    have hr := sub_pos.mpr hw'
    positivity
  have hV := Real.rpow_pos_of_pos P.volumes.prod_pos w
  have hpow : (t ^ 2) ^ w = t * t ^ (2*w-1) := by
    rw [← Real.rpow_natCast_mul ht.le, show (↑(2 : ℕ) : ℝ) * w = 1 + (2*w-1) by push_cast; ring,
      Real.rpow_add ht, Real.rpow_one]
  rw [DarVolumes.quotient, DarVolumes.quotient,
    show P.volumes.maxVol = 1 from hp.normalized, Real.one_rpow, mul_one, hv,
    Real.mul_rpow (sq_nonneg t) P.volumes.prod_pos.le, hpow,
    div_le_div_iff₀ hV (mul_pos (mul_pos ht (Real.rpow_pos_of_pos ht _)) hV)] at hl
  rw [Real.div_rpow Q.posM.le ht.le, div_mul_div_comm,
    one_le_div (mul_pos (mul_pos ht P.volumes.sum_pos) (Real.rpow_pos_of_pos ht _))]
  apply le_of_mul_le_mul_left _ (mul_pos hc hV)
  change _ ≤ _ * (Q.volumes.sumVol * Q.volumes.maxVol ^ (2*w-1))
  convert hl using 1 <;> ring

/-- The linear bound for a single piece, with its equality case. -/
theorem piece_bound (hn : 1 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (G.data w).Minimizer w n P) (Q : Bodies n) {t : ℝ} (ht : 0 < t)
    (hv : Q.volumes.prodVol = t ^ 2 * P.volumes.prodVol) :
    t * (1 + (2*w-1)) ≤ Q.volumes.sumVol / P.volumes.sumVol + (2*w-1)*Q.M ∧
    (Q.volumes.sumVol / P.volumes.sumVol + (2*w-1)*Q.M ≤ t * (1 + (2*w-1)) →
      Q.volumes.sumVol = t * P.volumes.sumVol ∧ Q.M = t) := by
  have hs := P.volumes.sum_pos
  have he := normalized_bound hn hw hw' hp Q ht hv
  obtain ⟨hl, hr⟩ := log_tangent (div_pos Q.volumes.sum_pos (mul_pos ht hs))
    (div_pos Q.posM ht) (by linarith : 0 < 2*w-1) he
  have hid : Q.volumes.sumVol / (t*P.volumes.sumVol) + (2*w-1) * (Q.M/t) =
      (Q.volumes.sumVol / P.volumes.sumVol + (2*w-1)*Q.M) / t := by
    field_simp
  rw [hid] at hl hr
  refine ⟨(mul_comm _ _).le.trans ((le_div_iff₀ ht).mp hl), fun h => ?_⟩
  obtain ⟨h₁,h₂⟩ := hr ((div_le_iff₀ ht).mpr (h.trans_eq (mul_comm _ _)))
  exact ⟨(div_eq_one_iff_eq (mul_pos ht hs).ne').mp h₁, (div_eq_one_iff_eq ht.ne').mp h₂⟩

/-- The central piece of a three-part division has its prescribed
fractions of both the maximum overlap and the sum volume. -/
theorem middle_rigidity (hn : 1 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (G.data w).Minimizer w n P) (A B C : Bodies n)
    {p q r : ℝ} (ha : 0 < p) (hb : 0 < q) (hc : 0 < r) (h : p+q+r = 1)
    (va : A.volumes.prodVol = p ^ 2 * P.volumes.prodVol)
    (vb : B.volumes.prodVol = q ^ 2 * P.volumes.prodVol)
    (vc : C.volumes.prodVol = r ^ 2 * P.volumes.prodVol)
    (hs : A.volumes.sumVol + B.volumes.sumVol + C.volumes.sumVol ≤ P.volumes.sumVol)
    (hm : A.M + B.M + C.M ≤ 1) :
    B.volumes.sumVol = q * P.volumes.sumVol ∧ B.M = q := by
  have h₁ := (piece_bound hn hw hw' hp A ha va).1
  have h₃ := (piece_bound hn hw hw' hp C hc vc).1
  apply (piece_bound hn hw hw' hp B hb vb).2
  have hsum := (div_le_one P.volumes.sum_pos).mpr hs
  rw [add_div, add_div] at hsum
  have hmax := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ 2*w-1)
  have he := congrArg (fun t => t * (1+(2*w-1))) h
  linarith only [h₁,h₃,hsum,hmax,he]

end Dar.Division
