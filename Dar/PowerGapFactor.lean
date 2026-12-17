module

public import Dar.PowerGap
public import Dar.PerturbedFactor

@[expose] public section

/-!
# The coefficient in the curvature comparison

Once the first form has been normalized to the identity, the two
power inequalities have different exponents. The degree of the
exterior power cancels in their ratio. The resulting coefficient
is the one already used for ordinary area measures.
-/

open LinearMap MeasureTheory Set
open scoped RealInnerProductSpace

namespace Dar.PowerGap
open Perturbed Competitor

variable {n k r : ℕ} {w P Q s m : ℝ}

/-- Combine the two weighted inequalities in degree k. -/
private theorem combine (P Q s : ℝ) (hw : 1/2 < w) (hw' : w < 1)
    (hP : 0 < P) (hQ : 0 < Q) {x y z : ℝ}
    (hl : Q^w * x ≤ c w^r * z) (hu : z ≤ s * c w^k * (P⁻¹)^w * y) :
    x ≤ s * c w^(k+r) / (P*Q)^w * y := by
  have hc := c_pos hw hw'
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hQ w)).mp
  refine (hl.trans (mul_le_mul_of_nonneg_left hu (pow_pos hc _).le)).trans_eq ?_
  rw [Real.inv_rpow hP.le,Real.mul_rpow hP.le hQ.le,pow_add]
  field_simp

private theorem coefficient (hn : k+r+1 = n) (hw : 1/2 < w) (hw' : w < 1)
    (hP : 0 < P) (hQ : 0 < Q) (s : ℝ) :
    s * c w^(k+r) / (P*Q)^w * (1-w)^(1-w) / w^w =
      c w^n * s / (w*P*(w*Q))^w := by
  have hw₀ : 0 < w := by linarith
  rw [← hn,pow_succ,Real.mul_rpow hP.le hQ.le,Real.mul_rpow (mul_pos hw₀ hP).le
    (mul_pos hw₀ hQ).le,Real.mul_rpow hw₀.le hP.le,Real.mul_rpow hw₀.le hQ.le]
  unfold c
  field_simp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {A B : V →ₗ[ℝ] V}

/-- In coordinates where the first quadratic form is the identity,
the two estimates on the sum imply a degree-independent upper bound
for the contact term. -/
theorem normalized (hA : A.IsPositive) (hB : B.IsPositive) (hn : k+r+1 = n)
    (hw : 1/2 < w) (hw' : w < 1) (hP : 0 < P) (hQ : 0 < Q) (hs : 0 < s)
    (hm : 0 < m) {H U : V → ℝ} (hU : ∀ v, 0 ≤ U v)
    (hd : ∀ v, ⟪A v,v⟫ - ⟪B v,v⟫ = (2*w-1)*m * U v)
    (hl : ∀ v, Q^w * power hA w v ≤ c w^r * H v)
    (hu : ∀ v, H v ≤ s * c w^k * (P⁻¹)^w * power hB (1-w) v) (v : V) :
    U v ≤ (c w^n * s / (w*P*(w*Q))^w)^(1/(2*w-1)) / m * ‖v‖^2 := by
  have hδ : 0 < 2*w-1 := by linarith
  have hc := c_pos hw hw'
  have hq : 0 < s * c w^(k+r) / (P*Q)^w := by positivity
  have hle (x : V) : ⟪B x,x⟫ ≤ ⟪A x,x⟫ :=
    sub_nonneg.mp ((mul_nonneg (mul_pos hδ hm).le (hU x)).trans_eq (hd x).symm)
  have h := estimate hA hB (sub_pos.mpr hw') (by linarith) (by ring) hq hle
    (fun x => combine P Q s hw hw' hP hQ (hl x) (hu x)) v
  rw [hd, show w - (1 - w) = 2*w - 1 by ring,coefficient hn hw hw' hP hQ s] at h
  rw [div_mul_eq_mul_div,le_div_iff₀ hm,mul_comm (U v)]
  exact (mul_le_mul_iff_right₀ hδ).mp (by simpa only [mul_assoc] using h)

/-- Specialization to the perturbed variational coefficients. -/
theorem perturbed {K₀ L₀ K L : ConvexBody (E n)} {ε : ℝ}
    (hA : A.IsPositive) (hB : B.IsPositive) (hn : k+r+1 = n)
    (hw : 1/2 < w) (hw' : w < 1) (hε : 0 ≤ ε)
    (hmin : Minimizer w ε K₀ L₀ K L)
    {H U : V → ℝ} (hU : ∀ v, 0 ≤ U v)
    (hd : ∀ x, ⟪A x,x⟫ - ⟪B x,x⟫ = (2*w-1)*(v K*v L)^w * U x)
    (hl : ∀ x, (volume.real (L : Set (E n)) / prefactor w ε K L)^w * power hA w x ≤
      c w^r * H x)
    (hu : ∀ x, H x ≤ (ratio w ε K₀ L₀ K L)⁻¹ * c w^k *
      (volume.real (K : Set (E n)) / prefactor w ε K L)⁻¹ ^ w * power hB (1-w) x)
    (x : V) : U x ≤ factor w ε K₀ L₀ K L * ‖x‖^2 := by
  have hn' : 0 < n := by omega
  have h := hmin.toNormalized
  have hpre := h.prefactor_pos hw hε
  have hP := div_pos ((pow_pos (v_pos h.left) n).trans_eq (v_pow hn' _)) hpre
  have hQ := div_pos ((pow_pos (v_pos h.right) n).trans_eq (v_pow hn' _)) hpre
  have hs := inv_pos.mpr (hmin.ratio_pos hn')
  have hm := Real.rpow_pos_of_pos h.product_pos w
  simpa only [factor,mul_div_assoc] using
    normalized hA hB hn hw hw' hP hQ hs hm hU hd hl hu x

end Dar.PowerGap
