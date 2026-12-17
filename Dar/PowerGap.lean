module

public import Dar.PowerGapIntegral
public import Dar.PowerGapScalar

@[expose] public section

/-!
# A sharp difference bound for two noncommuting operators

The powers in the hypothesis are their quadratic forms defined by
spectral calculus. Monotonicity bounds the spectrum of the smaller
operator by the crossing point of the two powers. Jensen's inequality
and the resolvent comparison along each difference eigenvector
therefore reduce the estimate to the scalar one.
-/

open LinearMap Set
open scoped RealInnerProductSpace

namespace Dar.PowerGap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {A B : V →ₗ[ℝ] V} {p r q : ℝ}

private theorem spectral_bound (hA : A.IsPositive) (hB : B.IsPositive) (hr : 0 < r)
    (hp : r < p) (hs : p+r = 1) (hq : 0 < q)
    (hle : ∀ x, ⟪B x,x⟫ ≤ ⟪A x,x⟫)
    (hpow : ∀ x, power hA p x ≤ q * power hB r x)
    (i : Fin (Module.finrank ℝ V)) :
    eig hB i ∈ Icc 0 (q ^ (p-r)⁻¹) := by
  have hh := (power_mono hA hB ⟨hr.trans hp,by linarith⟩ hle (basis hB i)).trans
    (hpow (basis hB i))
  rw [power,power,eval_basis,eval_basis] at hh
  refine ⟨eig_nonneg hB i,?_⟩
  rcases eq_or_lt_of_le (eig_nonneg hB i) with he|he
  · rw [← he]
    positivity
  apply (Real.rpow_le_rpow_iff he.le (by positivity) (sub_pos.mpr hp)).mp
  rw [Real.rpow_inv_rpow hq.le (sub_pos.mpr hp).ne',Real.rpow_sub he]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos he r)).mpr hh

private theorem jensen (hA : A.IsPositive) (hB : B.IsPositive) (hr : 0 < r)
    (hp : r < p) (hs : p+r = 1) (hq : 0 < q)
    (hle : ∀ x, ⟪B x,x⟫ ≤ ⟪A x,x⟫)
    (hpow : ∀ x, power hA p x ≤ q * power hB r x)
    {v : V} (hv : ‖v‖ = 1) :
    q * power hB r v - power hB p v ≤ q * ⟪B v,v⟫^r - ⟪B v,v⟫^p := by
  have hR : (q^(p-r)⁻¹)^(p-r) ≤ q :=
    (Real.rpow_inv_rpow hq.le (sub_pos.mpr hp).ne').le
  have hsum : ∑ i, ⟪v,basis hB i⟫^2 = 1 := by
    rw [(basis hB).sum_sq_inner_left,hv,one_pow]
  have hj := (concave hr hp hs hR).le_map_sum (fun i _ => sq_nonneg ⟪v,basis hB i⟫)
    hsum (fun i _ => spectral_bound hA hB hr hp hs hq hle hpow i)
  rw [← eval_id hB]
  unfold power eval
  simp only [smul_eq_mul,mul_sub,Finset.sum_sub_distrib] at hj
  rw [Finset.mul_sum]
  simpa only [id_eq,mul_left_comm q] using hj

private theorem difference_eigenvalue (hA : A.IsPositive) (hB : B.IsPositive) (hr : 0 < r)
    (hp : r < p) (hs : p+r = 1) (hq : 0 < q)
    (hle : ∀ x, ⟪B x,x⟫ ≤ ⟪A x,x⟫)
    (hpow : ∀ x, power hA p x ≤ q * power hB r x)
    {v : V} (hv : ‖v‖ = 1) {d : ℝ} (hd : 0 ≤ d) (hev : (A-B) v = d • v) :
    d ≤ (p-r) * (q * r^r / p^p) ^ (1/(p-r)) := by
  have hpos := hB.inner_nonneg_left v
  have hgain := power_gain hA hB (p := p) ⟨hr.trans hp,by linarith⟩
    (add_nonneg hpos hd) hpos (v := v) (by
      intro t ht
      rw [← add_assoc t]
      exact resolvent_gain hA hB hle hd hv hev ht)
  apply scalar hr hp hq hpos hd
  linarith only [hgain,hpow v,jensen hA hB hr hp hs hq hle hpow hv]

/-- The difference estimate for complementary exponents p > r > 0.
The constant is independent of the dimension and of the eigenbases. -/
theorem estimate (hA : A.IsPositive) (hB : B.IsPositive) (hr : 0 < r)
    (hp : r < p) (hs : p+r = 1) (hq : 0 < q)
    (hle : ∀ x, ⟪B x,x⟫ ≤ ⟪A x,x⟫)
    (hpow : ∀ x, power hA p x ≤ q * power hB r x) (x : V) :
    ⟪A x,x⟫ - ⟪B x,x⟫ ≤ (p-r) * (q * r^r / p^p) ^ (1/(p-r)) * ‖x‖^2 := by
  have hD : (A-B).IsPositive := by
    refine ⟨hA.isSymmetric.sub hB.isSymmetric,fun y => ?_⟩
    change 0 ≤ ⟪A y - B y, y⟫
    rw [inner_sub_left]
    exact sub_nonneg.mpr (hle y)
  let C := (p-r) * (q * r^r / p^p) ^ (1/(p-r))
  have hd (i : Fin (Module.finrank ℝ V)) : eig hD i ≤ C :=
    difference_eigenvalue hA hB hr hp hs hq hle hpow
      ((basis hD).norm_eq_one i) (eig_nonneg hD i) (hD.isSymmetric.apply_eigenvectorBasis rfl i)
  rw [← inner_sub_left,← LinearMap.sub_apply,← eval_id hD,← (basis hD).sum_sq_inner_left x]
  change eval hD id x ≤ C * _
  rw [mul_comm C,Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hd i) (sq_nonneg _))

end Dar.PowerGap
