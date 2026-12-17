module

public import Dar.RollingDet
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

/-!
# Scalar estimates for the difference of two positive operators

The scalar optimum follows directly from weighted arithmetic and
geometric means. The concavity interval for the difference of two
powers ends at their positive crossing.
-/

open Set

namespace Dar.PowerGap

variable {p r q R a d : ℝ}

/-- The sharp scalar bound obtained by writing the arithmetic mean
with weights r/p and (p-r)/p. -/
theorem scalar (hr : 0 < r) (hp : r < p) (hq : 0 < q)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (h : (a+d)^p ≤ q * a^r) :
    d ≤ (p-r) * (q * r^r / p^p) ^ (1/(p-r)) := by
  have hp' := hr.trans hp
  have hδ := sub_pos.mpr hp
  rcases eq_or_lt_of_le ha with h0|ha'
  · subst a
    rw [Real.zero_rpow hr.ne',mul_zero,zero_add] at h
    have := le_of_not_gt (fun h' : 0 < d => h.not_gt (Real.rpow_pos_of_pos h' _))
    exact this.trans (by positivity)
  have hgm := Real.geom_mean_le_arith_mean2_weighted (div_nonneg hr.le hp'.le)
    (div_nonneg hδ.le hp'.le) (show 0 ≤ p * (a/r) by positivity)
    (show 0 ≤ p * (d/(p-r)) by positivity) (by field_simp; ring)
  rw [show r/p * (p*(a/r)) + (p-r)/p * (p*(d/(p-r))) = a+d by field_simp] at hgm
  have hpow := (Real.rpow_le_rpow (by positivity) hgm hp'.le).trans h
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (show 0 ≤ p * (d/(p-r)) by positivity),div_mul_cancel₀ _ hp'.ne',
    div_mul_cancel₀ _ hp'.ne',Real.mul_rpow hp'.le (by positivity),
    Real.mul_rpow hp'.le (by positivity),Real.div_rpow ha hr.le] at hpow
  have hpp : p^p = p^r * p^(p-r) := by rw [← Real.rpow_add hp']; congr 1; ring
  have hq' : (d/(p-r))^(p-r) ≤ q * r^r / p^p := by
    rw [le_div_iff₀ (by positivity),hpp]
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos ha' r)
    calc
      _ = (p^r * (a^r/r^r) * (p^(p-r) * (d/(p-r))^(p-r))) * r^r := by
        field_simp
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hr.le r)).trans
        exact le_of_eq (by ring)
  rw [mul_comm,← div_le_iff₀ hδ,one_div]
  exact (Real.rpow_le_rpow_iff (by positivity) (by positivity) hδ).mp
    (by rw [Real.rpow_inv_rpow (by positivity) hδ.ne']; exact hq')

/-- Concavity up to the crossing of the two powers. -/
theorem concave (hr : 0 < r) (hp : r < p) (hs : p+r = 1)
    (hR : R^(p-r) ≤ q) :
    ConcaveOn ℝ (Icc 0 R) (fun x : ℝ => q * x^r - x^p) := by
  have hp' := hr.trans hp
  have hcont : Continuous (fun x : ℝ => q * x^r - x^p) :=
    (continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr hr.le)).sub
      (continuous_id.rpow_const fun _ => Or.inr hp'.le)
  let g (x : ℝ) := q * (r * x^(r-1)) - p * x^(p-1)
  let k (x : ℝ) := q * (r * ((r-1) * x^(r-1-1))) - p * ((p-1) * x^(p-1-1))
  apply concaveOn_of_hasDerivWithinAt2_nonpos (f' := g) (f'' := k)
    (convex_Icc 0 R) hcont.continuousOn
  · rw [interior_Icc]
    intro x hx
    have he := hx.1.ne'
    exact (((Real.hasDerivAt_rpow_const (p := r) (Or.inl he)).const_mul q).sub
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl he))).hasDerivWithinAt
  · rw [interior_Icc]
    intro x hx
    have he := hx.1.ne'
    exact ((((Real.hasDerivAt_rpow_const (p := r-1) (Or.inl he)).const_mul r).const_mul q).sub
      ((Real.hasDerivAt_rpow_const (p := p-1) (Or.inl he)).const_mul p)).hasDerivWithinAt
  · rw [interior_Icc]
    intro x hx
    have hh := (Real.rpow_le_rpow hx.1.le hx.2.le (sub_nonneg.mpr hp.le)).trans hR
    have he : k x = p * r * x^(r-1-1) * (x^(p-r)-q) := by
      have hpow : x^(p-1-1) = x^(r-1-1) * x^(p-r) := by
        rw [← Real.rpow_add hx.1]
        congr 1
        ring
      unfold k
      rw [hpow]
      linear_combination (q*r*x^(r-1-1) - p*x^(r-1-1)*x^(p-r)) * hs
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_pos hp' hr).le (Real.rpow_nonneg hx.1.le _)) (sub_nonpos.mpr hh)

end Dar.PowerGap
