module

public import Dar.SelectionMatrix

@[expose] public section

/-!
# The perturbed quotient

The argument of the denominator is the volume radius of the largest
translated intersection. The penalty is the sum of two first mixed
volumes with fixed reference bodies, less twice the geometric mean
of the two volume radii.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise

namespace Dar.Perturbed
open Competitor

noncomputable section

variable {n : ℕ}

/-- Volume radius without the unit ball normalization. -/
def v (K : ConvexBody (E n)) : ℝ := volume.real (K : Set (E n)) ^ (n : ℝ)⁻¹

/-- Pairing with the surface area measure of the first body. -/
def first (K X : ConvexBody (E n)) : ℝ := mixedQuermassintegral 0 K X

theorem first_eq_pair (hn : 0 < n) (K X : ConvexBody (E n)) :
    first K X = Dual.pair (areaMeasure (n-1) K) X := by
  have h := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure hn le_rfl K X
  rw [Nat.sub_self] at h
  exact h

def weight (K₀ L₀ : ConvexBody (E n)) : ℝ := Real.sqrt (v L₀ / v K₀)

def J (K₀ L₀ K L : ConvexBody (E n)) : ℝ :=
  weight K₀ L₀ * (first K₀ K / v K₀ ^ (n-1)) +
    (weight K₀ L₀)⁻¹ * (first L₀ L / v L₀ ^ (n-1)) - 2 * Real.sqrt (v K * v L)

def width (D : ConvexBody (E n)) : ℝ :=
  first (unitBall n) D / volume.real (unitBall n : Set (E n))

def σ (ε : ℝ) (D : ConvexBody (E n)) : ℝ := ε ^ 2 * width D

def Z (ε : ℝ) (D : ConvexBody (E n)) : ConvexBody (E n) :=
  D + σ ε D • unitBall n

def T (w ε : ℝ) (K₀ L₀ K L : ConvexBody (E n)) (m : ℝ) : ℝ :=
  (v K * v L) ^ w * m ^ (-(2*w-1)) - ε * J K₀ L₀ K L

def c (w : ℝ) : ℝ := w ^ w * (1-w) ^ (1-w)

def quotient (w ε : ℝ) (K₀ L₀ K L : ConvexBody (E n)) (m : ℝ) : ℝ :=
  c w * v (Z ε (K+L)) / T w ε K₀ L₀ K L m

/-- In this normalization the given translation already realizes the maximum. -/
structure Normalized (K L : ConvexBody (E n)) : Prop where
  unit : volume.real ((K : Set (E n)) ∩ L) = 1
  maximum : ∀ z : E n, volume.real ((K : Set (E n)) ∩ (z +ᵥ (L : Set (E n)))) ≤ 1

/-- The minimization problem with maximum overlap one. -/
structure Minimizer (w ε : ℝ) (K₀ L₀ K L : ConvexBody (E n)) : Prop extends Normalized K L where
  positive : 0 < T w ε K₀ L₀ K L 1
  minimal : ∀ X Y : ConvexBody (E n), Normalized X Y → 0 < T w ε K₀ L₀ X Y 1 →
    quotient w ε K₀ L₀ K L 1 ≤ quotient w ε K₀ L₀ X Y 1

variable {K₀ L₀ K L : ConvexBody (E n)}

theorem v_nonneg (K : ConvexBody (E n)) : 0 ≤ v K :=
  Real.rpow_nonneg measureReal_nonneg _

theorem v_pos (hK : (interior (K : Set (E n))).Nonempty) : 0 < v K :=
  Real.rpow_pos_of_pos (ENNReal.toReal_pos ((isOpen_interior.measure_pos volume hK).trans_le
    (measure_mono interior_subset)).ne' K.isCompact.measure_lt_top.ne) _

theorem v_pow (hn : 0 < n) (K : ConvexBody (E n)) :
    v K ^ n = volume.real (K : Set (E n)) :=
  Real.rpow_inv_natCast_pow measureReal_nonneg hn.ne'

theorem v_vadd (x : E n) (K : ConvexBody (E n)) : v (x +ᵥ K) = v K := by
  rw [v,v,coe_vadd,Measure.real,Measure.real,measure_vadd]

theorem v_smul (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) (K : ConvexBody (E n)) :
    v (r • K) = r * v K := by
  rw [v,v,coe_smul,Measure.real,Measure.real,Measure.addHaar_smul_of_nonneg _ hr,
    finrank_euclideanSpace_fin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hr _),
    Real.mul_rpow (pow_nonneg hr _) ENNReal.toReal_nonneg,
    Real.pow_rpow_inv_natCast hr hn.ne']

theorem first_nonneg (K L : ConvexBody (E n)) : 0 ≤ first K L :=
  mixedQuermassintegral_nonneg _ _ _

theorem first_vadd (x : E n) (K L : ConvexBody (E n)) : first K (x +ᵥ L) = first K L := by
  simpa only [zero_vadd,first] using mixedQuermassintegral_vadd 0 0 x K L

theorem first_smul (hn : 0 < n) {r : ℝ} (hr : 0 ≤ r) (K L : ConvexBody (E n)) :
    first K (r • L) = r * first K L := mixedQuermassintegral_smul_right hn hr K L

theorem first_self (hn : 0 < n) (K : ConvexBody (E n)) :
    first K K = volume.real (K : Set (E n)) := by
  rw [first,mixedQuermassintegral_self,quermassintegralMixed_zero hn]

theorem minkowski (hn : 2 ≤ n) (K L : ConvexBody (E n)) :
    v K ^ (n-1) * v L ≤ first K L := by
  have hp : 0 < n := by omega
  apply le_of_pow_le_pow_left₀ hp.ne' (first_nonneg K L)
  rw [mul_pow, pow_right_comm, v_pow hp, v_pow hp]
  have h := quermassintegralMixed_genMinkowski hn le_rfl K L
  rw [Nat.sub_self,quermassintegralMixed_zero hp,quermassintegralMixed_zero hp] at h
  exact h

theorem minkowski_eq (hn : 2 ≤ n) (hK : (interior (K : Set (E n))).Nonempty)
    (hL : (interior (L : Set (E n))).Nonempty) :
    first K L = v K ^ (n-1) * v L ↔ ∃ x : E n, ∃ r : ℝ, 0 < r ∧ L = x +ᵥ r • K := by
  have hp : 0 < n := by omega
  have h := quermassintegralMixed_genMinkowski_eq_iff hn le_rfl hK hL
  rw [Nat.sub_self,quermassintegralMixed_zero hp,quermassintegralMixed_zero hp] at h
  rw [← pow_left_inj₀ (first_nonneg K L) (mul_nonneg (pow_nonneg (v_nonneg K) _) (v_nonneg L))
    hp.ne',mul_pow,pow_right_comm (v K),v_pow hp,v_pow hp,first,h]
  constructor
  · rintro ⟨x,r,hr,he⟩
    exact ⟨x,r,hr,ConvexBody.ext (by rw [coe_vadd,coe_smul,he])⟩
  · rintro ⟨x,r,hr,rfl⟩
    exact ⟨x,r,hr,by rw [coe_vadd,coe_smul]⟩

end
end Dar.Perturbed
