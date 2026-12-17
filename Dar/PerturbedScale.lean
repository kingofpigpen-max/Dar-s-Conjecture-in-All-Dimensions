module

public import Dar.Perturbed
import TauCeti.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Invariance and normalization of the perturbed quotient

The penalty, the ball radius, and the denominator are homogeneous
of degree one under a common dilation. Starting from a maximizing
translation, division by the radius of the overlap therefore produces
an admissible competitor in the normalized minimum problem.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise

namespace Dar.Perturbed
open Competitor

variable {n : ℕ} {K₀ L₀ K L : ConvexBody (E n)} {t w ε m : ℝ}

theorem J_vadd (x y : E n) (K₀ L₀ K L : ConvexBody (E n)) :
    J K₀ L₀ (x +ᵥ K) (y +ᵥ L) = J K₀ L₀ K L := by
  simp only [J,first_vadd,v_vadd]

theorem J_smul (hn : 0 < n) (ht : 0 ≤ t) (K₀ L₀ K L : ConvexBody (E n)) :
    J K₀ L₀ (t • K) (t • L) = t * J K₀ L₀ K L := by
  have he : t * v K * (t * v L) = t^2 * (v K * v L) := by ring
  simp only [J,first_smul hn ht,v_smul hn ht,he,Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht]
  ring

theorem width_vadd (x : E n) (D : ConvexBody (E n)) : width (x +ᵥ D) = width D := by
  rw [width,width,first_vadd]

theorem width_smul (hn : 0 < n) (ht : 0 ≤ t) (D : ConvexBody (E n)) :
    width (t • D) = t * width D := by
  rw [width,width,first_smul hn ht,mul_div_assoc]

theorem σ_vadd (ε : ℝ) (x : E n) (D : ConvexBody (E n)) : σ ε (x +ᵥ D) = σ ε D := by
  rw [σ,σ,width_vadd]

theorem σ_smul (hn : 0 < n) (ht : 0 ≤ t) (ε : ℝ) (D : ConvexBody (E n)) :
    σ ε (t • D) = t * σ ε D := by
  rw [σ,σ,width_smul hn ht,mul_left_comm]

theorem Z_vadd (ε : ℝ) (x : E n) (D : ConvexBody (E n)) : Z ε (x +ᵥ D) = x +ᵥ Z ε D := by
  unfold Z
  rw [σ_vadd]
  simpa only [zero_vadd,add_zero] using Selection.sum_translate x 0 D (σ ε D • unitBall n)

theorem smul_sum (t : ℝ) (K L : ConvexBody (E n)) : t • (K+L) = t • K + t • L := by
  apply ConvexBody.ext
  rw [coe_smul,coe_add,coe_add,coe_smul,coe_smul]
  exact Set.image_add (DistribSMul.toAddMonoidHom (E n) t)

theorem Z_smul (hn : 0 < n) (ht : 0 ≤ t) (ε : ℝ) (D : ConvexBody (E n)) :
    Z ε (t • D) = t • Z ε D := by
  unfold Z
  rw [σ_smul hn ht,smul_sum,mul_smul]

theorem T_vadd (w ε : ℝ) (x y : E n) (K₀ L₀ K L : ConvexBody (E n)) (m : ℝ) :
    T w ε K₀ L₀ (x +ᵥ K) (y +ᵥ L) m = T w ε K₀ L₀ K L m := by
  simp only [T,v_vadd,J_vadd]

theorem T_smul (hn : 0 < n) (ht : 0 < t) (w ε : ℝ)
    (K₀ L₀ K L : ConvexBody (E n)) (m : ℝ) :
    T w ε K₀ L₀ (t • K) (t • L) (t*m) = t * T w ε K₀ L₀ K L m := by
  have hex : (t^2)^w * t^(-(2*w-1)) = t := by
    rw [← Real.rpow_natCast_mul ht.le 2 w,← Real.rpow_add ht]
    norm_num
  have he : t * v K * (t * v L) = t^2 * (v K * v L) := by ring
  simp only [T,v_smul hn ht.le,J_smul hn ht.le,he]
  rw [Real.mul_rpow_of_nonneg_left (sq_nonneg t),Real.mul_rpow_of_nonneg_left ht.le,
    mul_mul_mul_comm,hex]
  ring

theorem quotient_vadd (w ε : ℝ) (x y : E n) (K₀ L₀ K L : ConvexBody (E n)) (m : ℝ) :
    quotient w ε K₀ L₀ (x +ᵥ K) (y +ᵥ L) m = quotient w ε K₀ L₀ K L m := by
  rw [quotient,quotient,T_vadd,Selection.sum_translate,Z_vadd,v_vadd]

theorem quotient_smul (hn : 0 < n) (ht : 0 < t) (w ε : ℝ)
    (K₀ L₀ K L : ConvexBody (E n)) (m : ℝ) :
    quotient w ε K₀ L₀ (t • K) (t • L) (t*m) = quotient w ε K₀ L₀ K L m := by
  rw [quotient,quotient,T_smul hn ht,← smul_sum,Z_smul hn ht.le,v_smul hn ht.le,
    mul_left_comm,mul_div_mul_left _ _ ht.ne']

/-- Translating both bodies by the same vector preserves their maximum position. -/
theorem Normalized.vadd (h : Normalized K L) (x : E n) :
    Normalized (x +ᵥ K) (x +ᵥ L) := by
  constructor
  · rw [coe_vadd,coe_vadd,← vadd_set_inter,Measure.real,measure_vadd]
    exact h.unit
  · intro z
    rw [coe_vadd,coe_vadd,vadd_comm z x,← vadd_set_inter,Measure.real,measure_vadd]
    exact h.maximum z

theorem Minimizer.vadd (h : Minimizer w ε K₀ L₀ K L) (x : E n) :
    Minimizer w ε K₀ L₀ (x +ᵥ K) (x +ᵥ L) := by
  refine ⟨h.toNormalized.vadd x,?_,?_⟩
  · rw [T_vadd]
    exact h.positive
  · rw [quotient_vadd]
    exact h.minimal

/-- The volume of any translated intersection of two dilates. -/
theorem overlap_smul (ht : 0 < t) (K L : ConvexBody (E n)) (z : E n) :
    volume.real ((↑(t • K) : Set (E n)) ∩ (z +ᵥ (↑(t • L) : Set (E n)))) =
      t ^ n * volume.real ((K : Set (E n)) ∩ ((t⁻¹ • z) +ᵥ (L : Set (E n)))) := by
  have he : z +ᵥ (t • (L : Set (E n))) = t • ((t⁻¹ • z) +ᵥ (L : Set (E n))) := by
    change (z + ·) '' ((t • ·) '' (L : Set (E n))) =
      (t • ·) '' (((t⁻¹ • z) + ·) '' (L : Set (E n)))
    simp only [image_image,smul_add,smul_inv_smul₀ ht.ne']
  rw [coe_smul,coe_smul,he,← smul_set_inter₀ ht.ne',Measure.real,
    Measure.addHaar_smul_of_nonneg _ ht.le,finrank_euclideanSpace_fin,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg ht.le _)]
  rfl

/-- A pair in maximum position is normalized by the reciprocal
of the radius of the intersection. -/
theorem Normalized.of_max (_hn : 0 < n) (hm : 0 < m)
    (hvol : volume.real ((K : Set (E n)) ∩ L) = m^n)
    (hmax : ∀ z : E n, volume.real ((K : Set (E n)) ∩ (z +ᵥ (L : Set (E n)))) ≤ m^n) :
    Normalized (m⁻¹ • K) (m⁻¹ • L) := by
  have he : (m⁻¹)^n * m^n = 1 := by rw [← mul_pow,inv_mul_cancel₀ hm.ne',one_pow]
  constructor
  · have hz := overlap_smul (inv_pos.mpr hm) K L 0
    rwa [zero_vadd,smul_zero,zero_vadd,hvol,he] at hz
  · intro z
    rw [overlap_smul (inv_pos.mpr hm),← he]
    exact mul_le_mul_of_nonneg_left (hmax _) (pow_nonneg (inv_pos.mpr hm).le _)

/-- Comparison with an arbitrary admissible pair. The translating vector
realizing the overlap need not be zero. -/
theorem Minimizer.compare (h : Minimizer w ε K₀ L₀ K L) (hn : 0 < n)
    (X Y : ConvexBody (E n)) (z : E n) (hm : 0 < m)
    (hvol : volume.real ((X : Set (E n)) ∩ (z +ᵥ (Y : Set (E n)))) = m^n)
    (hmax : ∀ x : E n, volume.real ((X : Set (E n)) ∩ (x +ᵥ (Y : Set (E n)))) ≤ m^n)
    (hp : 0 < T w ε K₀ L₀ X Y m) :
    quotient w ε K₀ L₀ K L 1 ≤ quotient w ε K₀ L₀ X Y m := by
  have hx : Normalized (m⁻¹ • ((0 : E n) +ᵥ X)) (m⁻¹ • (z +ᵥ Y)) := by
    apply Normalized.of_max hn hm
    · rwa [zero_vadd,coe_vadd]
    · intro x
      rw [zero_vadd,coe_vadd,vadd_vadd]
      exact hmax _
  have ht := T_smul hn (inv_pos.mpr hm) w ε K₀ L₀ ((0 : E n) +ᵥ X) (z +ᵥ Y) m
  rw [inv_mul_cancel₀ hm.ne',T_vadd] at ht
  have hq := quotient_smul hn (inv_pos.mpr hm) w ε K₀ L₀ ((0 : E n) +ᵥ X) (z +ᵥ Y) m
  rw [inv_mul_cancel₀ hm.ne',quotient_vadd] at hq
  exact (h.minimal _ _ hx (ht.symm ▸ mul_pos (inv_pos.mpr hm) hp)).trans_eq hq

end Dar.Perturbed
