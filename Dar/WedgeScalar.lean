module

public import Dar.WedgeDiagonal

@[expose] public section

/-!
# Scalar minimization for two weighted displacements

All formulas remain valid at zero. In particular the quadratic cost
of a prescribed displacement is zero in a common null direction.
-/

open Set

namespace Dar.Wedge

variable {a b s t p q : ℝ}

noncomputable def cost (s t a b : ℝ) := a*b/(s*b+t*a)

theorem cost_nonneg (hs : 0 < s) (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ cost s t a b := by unfold cost; positivity

theorem cost_attained (hs : 0 < s) (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℝ) :
    ∃ x y : ℝ, s*x + t*y = z ∧
      s*(x^2*a)+t*(y^2*b) = z^2*cost s t a b := by
  unfold cost
  by_cases h : s*b+t*a = 0
  · have ha' := (mul_eq_zero.mp ((add_eq_zero_iff_of_nonneg
      (mul_nonneg hs.le hb) (mul_nonneg ht.le ha)).mp h).2).resolve_left ht.ne'
    exact ⟨z/s,0,by field_simp; ring,by simp [ha']⟩
  · refine ⟨z*b/(s*b+t*a),z*a/(s*b+t*a),?_,?_⟩ <;> field_simp

theorem cost_le (hs : 0 < s) (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) :
    cost s t a b ≤ ((p/s)^p * (q/t)^q) * a^p * b^q := by
  rcases ha.eq_or_lt with rfl|ha
  · simp [cost,Real.zero_rpow hp.ne']
  rcases hb.eq_or_lt with rfl|hb
  · simp [cost,Real.zero_rpow hq.ne']
  have hd : 0 < s*b+t*a := by positivity
  have h := Real.geom_mean_le_arith_mean2_weighted hp.le hq.le
    (show 0 ≤ s*b/p by positivity) (show 0 ≤ t*a/q by positivity) hpq
  rw [mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hq.ne'] at h
  rw [cost,div_le_iff₀ hd]
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by positivity))
  have hu := Real.rpow_add ha p q
  have hv := Real.rpow_add hb p q
  rw [hpq,Real.rpow_one] at hu hv
  rw [Real.div_rpow hp.le hs.le,Real.div_rpow hq.le ht.le,
    Real.div_rpow (by positivity) hp.le,Real.div_rpow (by positivity) hq.le,
    Real.mul_rpow hs.le hb.le,Real.mul_rpow ht.le ha.le]
  apply le_of_eq
  field_simp
  linear_combination b * hu + (a^p * a^q) * hv

theorem product_power {ι : Type*} {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (s : Finset ι) (p : ℝ) :
    ∏ i ∈ s, (x i)^p = (∏ i ∈ s, x i)^p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,ih,
      Real.mul_rpow (hx _) (Finset.prod_nonneg (fun _ _ => hx _))]

theorem entry_cost_le {k : ℕ} {ι : Type*} [LinearOrder ι] {a b : ι → ℝ}
    (hs : 0 < s) (ht : 0 < t) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (I : powersetCard ι k) :
    entry (fun i => cost s t (a i) (b i)) I ≤
      ((p/s)^p * (q/t)^q)^k * (entry a I)^p * (entry b I)^q := by
  let J := powersetCard.ofFinEmbEquiv.symm I
  have h := Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => cost_nonneg hs ht (ha (J i)) (hb (J i)))
    (fun i _ => cost_le hs ht (ha (J i)) (hb (J i)) hp hq hpq)
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,product_power (fun i => ha (J i)),
    product_power (fun i => hb (J i))] at h
  exact h

end Dar.Wedge
