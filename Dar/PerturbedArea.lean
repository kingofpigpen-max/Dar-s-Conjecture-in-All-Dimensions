module

public import Dar.PerturbedVariation

@[expose] public section

/-!
# The surface area identities for the perturbed problem

Each term on the right is a nonnegative measure. We keep the common
positive denominator as a factor in the identity so that the signs of
the coefficients are transparent.
-/

open MeasureTheory Set ConvexBody HasOuterApproxClosed
open scoped Pointwise ENNReal

namespace Dar.Perturbed
open Competitor

variable {n : ℕ} {K L K₀ L₀ C : ConvexBody (E n)} {μ ν : Measure (U n)} {ε w : ℝ}

theorem weight_swap (K L : ConvexBody (E n)) : weight L K = (weight K L)⁻¹ := by
  rw [weight,weight,← Real.sqrt_inv,inv_div]

theorem T_swap (w ε : ℝ) (K₀ L₀ K L : ConvexBody (E n)) (m : ℝ) :
    T w ε L₀ K₀ L K m = T w ε K₀ L₀ K L m := by
  unfold T J
  rw [weight_swap,inv_inv,mul_comm (v L) (v K)]
  ring

theorem quotient_swap (w ε : ℝ) (K₀ L₀ K L : ConvexBody (E n)) (m : ℝ) :
    quotient w ε L₀ K₀ L K m = quotient w ε K₀ L₀ K L m := by
  rw [quotient,quotient,T_swap,add_comm L K]

theorem Normalized.swap (h : Normalized K L) : Normalized L K := by
  refine ⟨by rw [inter_comm,h.unit],?_⟩
  intro z
  have he := h.maximum (-z)
  rw [Measure.real,← measure_vadd volume z,vadd_set_inter,vadd_neg_vadd,inter_comm] at he
  exact he

theorem Minimizer.swap (h : Minimizer w ε K₀ L₀ K L) : Minimizer w ε L₀ K₀ L K := by
  refine ⟨h.toNormalized.swap,by rw [T_swap]; exact h.positive,?_⟩
  intro X Y hxy ht
  rw [T_swap] at ht
  rw [quotient_swap,quotient_swap w ε K₀ L₀ Y X]
  exact h.minimal Y X hxy.swap ht

private theorem integral_scale (M : Measure (U n)) {a : ℝ} (ha : 0 ≤ a) (f : U n → ℝ) :
    massTest (ENNReal.ofReal a • M) f = a*massTest M f := by
  rw [massTest,massTest,integral_smul_measure, ENNReal.toReal_ofReal ha,smul_eq_mul]
  ring

private theorem integral_sum (M N : Measure (U n)) [IsFiniteMeasure M] [IsFiniteMeasure N]
    {f : U n → ℝ} (hf : Continuous f) :
    massTest (M+N) f = massTest M f + massTest N f := by
  have hi (P : Measure (U n)) [IsFiniteMeasure P] : Integrable f P :=
    hf.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  rw [massTest,massTest,massTest,integral_add_measure (hi M) (hi N),add_div]

private theorem area_ext (hn : 0 < n) {M N : Measure (U n)} [IsFiniteMeasure M] [IsFiniteMeasure N]
    (h : ∀ f : U n → ℝ, Continuous f → massTest M f = massTest N f) : M = N := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact (div_left_inj₀ (by positivity : (n:ℝ) ≠ 0)).mp (h f f.continuous)

noncomputable def prefactor (w ε : ℝ) (K L : ConvexBody (E n)) :=
  w*(v K*v L)^w + ε*Real.sqrt (v K*v L)

noncomputable def ratio (w ε : ℝ) (K₀ L₀ K L : ConvexBody (E n)) :=
  T w ε K₀ L₀ K L 1 / volume.real (Z ε (K+L) : Set (E n))

noncomputable def ballFactor (ε : ℝ) (D : ConvexBody (E n)) :=
  ε^2 * first (Z ε D) (unitBall n) / volume.real (unitBall n : Set (E n))

noncomputable def charged (a : ℝ) (K : ConvexBody (E n)) :=
  ENNReal.ofReal a • areaMeasure (n-1) K

theorem scale_finite (μ : Measure (U n)) [IsFiniteMeasure μ] (a : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal a • μ) := by
  constructor
  rw [smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

instance chargedFinite (a : ℝ) (K : ConvexBody (E n)) : IsFiniteMeasure (charged a K) := by
  exact scale_finite _ _

private theorem charged_test (K : ConvexBody (E n)) {a : ℝ} (ha : 0 ≤ a) (f : U n → ℝ) :
    massTest (charged a K) f = a*test K f := by
  rw [charged,integral_scale _ ha,massTest,test,div_eq_inv_mul]

/-- The first equation of (B.2) multiplied by T. Applying this result
to the swapped minimum gives the second equation. -/
theorem Minimizer.area_identity (hmin : Minimizer w ε K₀ L₀ K L) (hn : 2 ≤ n)
    (hw : 1/2 < w) (hw' : w < 1) (hε : 0 ≤ ε) (hc : Contacts K L C μ ν)
    (hk : (0 : E n) ∈ interior (K : Set (E n))) :
    charged (prefactor w ε K L / volume.real (K : Set (E n))) K =
      charged (ratio w ε K₀ L₀ K L) (Z ε (K+L)) +
      charged (ratio w ε K₀ L₀ K L * ballFactor ε (K+L)) (unitBall n) +
      ENNReal.ofReal ((2*w-1)*(v K*v L)^w) • μ +
      charged (ε*weight K₀ L₀ / v K₀ ^ (n-1)) K₀ := by
  have := hc.finite
  have ht : 0 ≤ (v K*v L)^w := Real.rpow_nonneg (mul_nonneg (v_nonneg _) (v_nonneg _)) _
  have hp : 0 ≤ prefactor w ε K L / volume.real (K : Set (E n)) :=
    div_nonneg (add_nonneg (mul_nonneg (by linarith) ht) (mul_nonneg hε (Real.sqrt_nonneg _)))
      measureReal_nonneg
  have hr : 0 ≤ ratio w ε K₀ L₀ K L := div_nonneg hmin.positive.le measureReal_nonneg
  have hb : 0 ≤ ballFactor ε (K+L) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (first_nonneg _ _)) measureReal_nonneg
  have hd := mul_nonneg (by linarith : 0 ≤ 2*w-1) ht
  have hg : 0 ≤ ε*weight K₀ L₀ / v K₀ ^ (n-1) :=
    div_nonneg (mul_nonneg hε (Real.sqrt_nonneg _)) (pow_nonneg (v_nonneg _) _)
  have := scale_finite μ ((2*w-1)*(v K*v L)^w)
  apply area_ext (by omega)
  intro f hf
  rw [integral_sum _ _ hf,integral_sum _ _ hf,integral_sum _ _ hf,
    charged_test _ hp,charged_test _ hr,charged_test _ (mul_nonneg hr hb),integral_scale _ hd,
    charged_test _ hg]
  have he := hmin.variation hn hw hw' hε hc hk hf
  unfold prefactor ratio ballFactor
  unfold sumTest penaltyTest at he
  linear_combination he

end Dar.Perturbed
