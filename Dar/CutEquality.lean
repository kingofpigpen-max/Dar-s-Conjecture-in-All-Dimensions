module

public import Dar.DivisionRigidity
public import Dar.Cuts
public import Dar.Model

@[expose] public section

/-!
# Equality for a cut with balanced contact measures

For a piece of volume fraction p, the overlap contribution from the
first mixed volume is p times the volume radius of the normalized
overlap. For the Minkowski sum the ordinary volume estimate suffices.
-/

namespace Dar.Cut

variable {n : ℕ} {w p q : ℝ} {P : Bodies n}

noncomputable def contribution (p : ℝ) (Q : Bodies n) :=
  p * (Q.M / p) ^ (n : ℝ)⁻¹

private theorem compare (hn : 0 < n) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w n P) (Q : Bodies n) (h : 0 < p)
    (hv : Q.volumes.prodVol = p^2 * P.volumes.prodVol) :
    1 ≤ Q.volumes.sumVol / (p * P.volumes.sumVol) *
      ((Q.M / p) ^ (n : ℝ)⁻¹) ^ ((n:ℝ) * (2*w-1)) := by
  rw [Real.rpow_natCast_mul (Real.rpow_nonneg (div_pos Q.posM h).le _)]
  rw [Real.rpow_inv_natCast_pow (div_pos Q.posM h).le hn.ne']
  exact Division.normalized_bound hn hw hw' hp Q h hv

private theorem recover (hn : 0 < n) (hp : (model.data w).Minimizer w n P)
    (Q : Bodies n) (h : 0 < p) (hv : Q.volumes.prodVol = p^2 * P.volumes.prodVol)
    (he : (Q.M / p) ^ (n : ℝ)⁻¹ = 1 ∧ Q.volumes.sumVol / (p * P.volumes.sumVol) = 1) :
    Q.M = p ∧ Q.volumes.sumVol = p * P.volumes.sumVol ∧
    (model.data w).D n = Q.volumes.quotient w n := by
  have hM : Q.M = p := by
    have hh := congrArg (fun x : ℝ => x ^ n) he.1
    simp only [Real.rpow_inv_natCast_pow (div_pos Q.posM h).le hn.ne',one_pow] at hh
    exact (div_eq_one_iff_eq h.ne').mp hh
  have hs := (div_eq_one_iff_eq (mul_pos h P.volumes.sum_pos).ne').mp he.2
  refine ⟨hM,hs,?_⟩
  rw [hp.attained]
  change P.volumes.quotient w n = _
  rw [DarVolumes.quotient,DarVolumes.quotient,show P.volumes.maxVol = 1 from hp.normalized,
    Real.one_rpow,mul_one,hs,show Q.volumes.maxVol = p from hM,hv,
    Real.mul_rpow (sq_nonneg p) P.volumes.prod_pos.le,← Real.rpow_natCast_mul h.le]
  have he' : (↑(2:ℕ):ℝ) * w = 1 + (2*w-1) := by push_cast; ring
  rw [he', Real.rpow_add h, Real.rpow_one]
  have hh := Real.rpow_pos_of_pos h (2*w-1)
  have ht := Real.rpow_pos_of_pos P.volumes.prod_pos w
  field_simp

theorem equality (hn : 0 < n) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w n P) (A B : Bodies n)
    (ha : 0 < p) (hb : 0 < q) (h : p+q = 1)
    (hA : A.volumes.prodVol = p^2 * P.volumes.prodVol)
    (hB : B.volumes.prodVol = q^2 * P.volumes.prodVol)
    (hs : A.volumes.sumVol + B.volumes.sumVol ≤ P.volumes.sumVol)
    (hm : contribution p A + contribution q B ≤ 1) :
    (A.M = p ∧ A.volumes.sumVol = p * P.volumes.sumVol ∧
      (model.data w).D n = A.volumes.quotient w n) ∧
    (B.M = q ∧ B.volumes.sumVol = q * P.volumes.sumVol ∧
      (model.data w).D n = B.volumes.quotient w n) := by
  have hd : p * (A.volumes.sumVol / (p * P.volumes.sumVol)) +
      q * (B.volumes.sumVol / (q * P.volumes.sumVol)) ≤ 1 := by
    rw [← mul_div_assoc, ← mul_div_assoc, mul_div_mul_left _ _ ha.ne',
      mul_div_mul_left _ _ hb.ne', ← add_div]
    exact (div_le_one P.volumes.sum_pos).mpr hs
  obtain ⟨he,hf⟩ := balanced_cut_rigidity
    (mul_pos (Nat.cast_pos.mpr hn) (show 0 < 2*w-1 by linarith)) ha hb h
    (Real.rpow_pos_of_pos (div_pos A.posM ha) _) (Real.rpow_pos_of_pos (div_pos B.posM hb) _)
    (div_pos A.volumes.sum_pos (mul_pos ha P.volumes.sum_pos))
    (div_pos B.volumes.sum_pos (mul_pos hb P.volumes.sum_pos)) hm hd
    (compare hn hw hw' hp A ha hA) (compare hn hw hw' hp B hb hB)
  exact ⟨recover hn hp A ha hA he, recover hn hp B hb hB hf⟩

end Dar.Cut
