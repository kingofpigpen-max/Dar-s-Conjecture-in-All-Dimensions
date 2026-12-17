module

public import Dar.MixedInterpolation
public import TauCeti.Analysis.Fourier.RieszTransform.Kernel

@[expose] public section

/-!
# Recovery from the first Riesz transforms

A mixed second derivative is bounded in the second moment. Each of
its first Riesz transforms can be written as a first Riesz transform
of a pure derivative. Interpolation followed by the identity for the
sum of squares of the Riesz transforms recovers the mixed derivative
in the strong three-halves norm.
-/

open MeasureTheory Set Filter Topology TauCeti
open scoped ENNReal NNReal

namespace Dar.MixedDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {ι J : Type*} [Fintype J] {L : Filter ι}
  {u : ι → Lp ℂ 2 (volume : Measure E)} {M : ℝ}

theorem exponent : (1 : ℝ≥0∞) < 3/2 := by
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

theorem exponent_finite : (3/2:ℝ≥0∞) ≠ ∞ :=
  ENNReal.div_ne_top (by norm_num) (by norm_num)

omit [Nontrivial E] in
theorem first (hu : ∀ i, ‖u i‖ ≤ M) (v w : E) (g : ι → Lp ℂ 2 (volume : Measure E))
    (he : ∀ i, rieszTransform ℂ v (u i) = rieszTransform ℂ w (g i))
    (hg : Tendsto (fun i => ∫⁻ x, ‖g i x‖ₑ) L (𝓝 0)) :
    Tendsto (fun i => eLpNorm (rieszTransform ℂ v (u i)) (3/2) volume) L (𝓝 0) := by
  obtain ⟨A,hA⟩ := exists_mul_volume_lt_enorm_rieszTransform_le (F := ℂ) w
  apply interpolation_limit (a := fun i => A * ∫⁻ x, ‖g i x‖ₑ)
    (b := ‖rieszTransform ℂ v‖ * M)
  · intro i r
    rw [he]
    exact hA _ _
  · simpa using ENNReal.Tendsto.const_mul (a := (A : ℝ≥0∞)) hg (Or.inr ENNReal.coe_ne_top)
  · intro i
    exact (rieszTransform ℂ v).le_opNorm_of_le (hu i)

theorem second (v : E) (h : Tendsto (fun i => eLpNorm (u i) (3/2) volume) L (𝓝 0)) :
    Tendsto (fun i => eLpNorm (rieszTransform ℂ v (u i)) (3/2) volume) L (𝓝 0) := by
  obtain ⟨C,hC⟩ := exists_eLpNorm_rieszTransform_le (E := E) (F := ℂ) exponent exponent_finite
  have hc := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞) * ‖v‖₊) h
    (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top))
  rw [mul_zero] at hc
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc
    (fun _ => zero_le) (fun i => hC v (u i))

theorem recover (b : OrthonormalBasis J ℝ E) (hu : ∀ i, ‖u i‖ ≤ M)
    (h : ∀ j, ∃ w : E, ∃ g : ι → Lp ℂ 2 (volume : Measure E),
      (∀ i, rieszTransform ℂ (b j) (u i) = rieszTransform ℂ w (g i)) ∧
      Tendsto (fun i => ∫⁻ x, ‖g i x‖ₑ) L (𝓝 0)) :
    Tendsto (fun i => eLpNorm (u i) (3/2) volume) L (𝓝 0) := by
  let G := fun j i => rieszTransform ℂ (b j) (rieszTransform ℂ (b j) (u i))
  have hl (j : J) : Tendsto (fun i => eLpNorm (G j i) (3/2) volume) L (𝓝 0) := by
    obtain ⟨w,g,he,hg⟩ := h j
    exact second _ (first hu _ w g he hg)
  have hsum : Tendsto (fun i => ∑ j, eLpNorm (G j i) (3/2) volume) L (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun j _ => hl j)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
  intro i
  have he : ∑ j, G j i = -(u i) := by
    have hh := DFunLike.congr_fun (sum_rieszTransform_compL_rieszTransform (F := ℂ) b) (u i)
    rw [sum_apply] at hh
    exact hh
  have hs := Lp.coeFn_finsetSum Finset.univ (fun j => G j i)
  rw [he] at hs
  change eLpNorm (u i) (3/2) volume ≤ ∑ j, eLpNorm (G j i) (3/2) volume
  rw [← eLpNorm_neg,← eLpNorm_congr_ae (Lp.coeFn_neg _),eLpNorm_congr_ae hs]
  exact eLpNorm_sum_le exponent.le

end Dar.MixedDerivative
