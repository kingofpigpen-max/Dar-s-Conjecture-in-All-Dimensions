module

public import Dar.CouplingMeasures
public import Dar.CouplingLinear

@[expose] public section

/-!
# Probability kernels for a minimizing pair

Dividing the boundary inequality by the positive denominator gives the
weighted inequality on a compact space. Separation and disintegration
now give the four probability kernels.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise

namespace Dar.Boundary.RegularPair
open Competitor Perturbed Coupling

variable {n : ℕ} [NeZero n] {K₀ L₀ : ConvexBody (E n)} {w ε : ℝ}
  (P : RegularPair w ε K₀ L₀)

theorem alpha_pos (hw : 1/2 < w) (hε : 0 ≤ ε) : 0 < P.alpha :=
  div_pos (P.minimum.toNormalized.prefactor_pos hw hε) P.minimum.positive

theorem delta_pos (hw : 1/2 < w) : 0 < P.delta :=
  div_pos (mul_pos (by linarith)
    (Real.rpow_pos_of_pos (mul_pos (v_pos P.minimum.toNormalized.left)
      (v_pos P.minimum.toNormalized.right)) _)) P.minimum.positive

private theorem index_integral {a : ℝ} (ha : 0 ≤ a) {μ : Measure (U n × E n)}
    {μ₀ : Measure P.Index} (he : μ₀.map P.label = ENNReal.ofReal a • μ)
    {f : U n × E n → ℝ} (hf : Continuous f) :
    (∫ i, f (P.label i) ∂μ₀) = a * ∫ z, f z ∂μ := by
  rw [← integral_map P.label_continuous.measurable.aemeasurable hf.aestronglyMeasurable, he,
    integral_smul_measure, ENNReal.toReal_ofReal ha, smul_eq_mul]

/-- The geometric boundary inequality gives the hypothesis of the
compact coupling theorem with the five prescribed measures. -/
theorem coupling_inequality (hn : 2 ≤ n) (hw : 1/2 < w) (hε : 0 ≤ ε) :
    Inequality P.label P.ΛK P.ΛL P.ΛD P.τK P.τL := by
  intro F G H hF hG hH hle
  have ha := (P.alpha_pos hw hε).le
  have hd := (P.delta_pos hw).le
  rw [P.index_integral hd (P.map_ΛK hn) hF.cont, P.index_integral hd (P.map_ΛL hn) hG.cont,
    P.index_integral (inv_nonneg.mpr measureReal_nonneg) (P.map_ΛD hn) hH.cont,
    P.index_integral (div_nonneg ha measureReal_nonneg) (P.map_τK hn) hF.cont,
    P.index_integral (div_nonneg ha measureReal_nonneg) (P.map_τL hn) hG.cont,
    shifted, integral_map (continuous_unshift _).measurable.aemeasurable
      hH.cont.aestronglyMeasurable]
  have h := div_le_div_of_nonneg_right (P.test F G H hF hG hH hle) P.minimum.positive.le
  simp only [cost, Prod.fst_zero, Prod.snd_zero, add_zero, ratio] at h
  simp only [unshift, alpha, delta, value]
  convert h using 1 <;> ring_nf
  rw [mul_inv_cancel₀ P.minimum.positive.ne', one_mul]

/-- The probability kernels of the boundary decomposition exist in
every dimension in which the regularized boundary inequality holds. -/
theorem decomposition (hn : 2 ≤ n) (hw : 1/2 < w) (hε : 0 ≤ ε) :
    Nonempty (Decomposition P.label P.ΛK P.ΛL P.ΛD P.τK P.τL) := by
  have := P.finite_ΛK hn
  have := P.finite_ΛL hn
  have := P.finite_ΛD hn
  have := P.finite_τK hn
  have := P.finite_τL hn
  exact exists_decomposition P.label_continuous
    ((P.coupling_inequality hn hw hε).plan P.label_continuous)

end Dar.Boundary.RegularPair
