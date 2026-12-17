module

public import TauCeti.MeasureTheory.Integral.Marcinkiewicz.General

@[expose] public section

/-!
# Interpolation of a weak first moment and a second moment

The strong exponent three halves is convenient for controlling a
second Riesz transform. The first moment need only be small in the
weak sense. Apply the distribution function estimate with a constant
function on a one-point probability space.
-/

open MeasureTheory Set Filter Topology TauCeti
open scoped ENNReal NNReal

namespace Dar.MixedDerivative

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] {ι : Type*} {L : Filter ι}

theorem interpolation {f : E → F} (hf : AEStronglyMeasurable f μ) {a b : ℝ≥0∞}
    (h₁ : ∀ r : ℝ≥0∞, r * μ {y | r < ‖f y‖ₑ} ≤ a)
    (h₂ : ∀ r : ℝ≥0∞, r ^ (2:ℝ) * μ {y | r < ‖f y‖ₑ} ≤ b)
    {c : ℝ} (hc : 0 < c) :
    (∫⁻ y, ‖f y‖ₑ ^ (3/2 : ℝ) ∂μ) ≤ ENNReal.ofReal (3 * c ^ (-(1/2) : ℝ)) * a +
      ENNReal.ofReal (3 * c ^ (1/2 : ℝ)) * b := by
  have hi := lintegral_rpow_le_of_meas_ofReal_lt_le (μ := Measure.dirac ())
    (f := fun _ => (1:ℝ≥0∞)) (u := fun y => ‖f y‖ₑ) (A₀ := a) (A₁ := b)
    (p₀ := 1) (p := 3/2) (p₁ := 2) aemeasurable_const hf.eNorm
    (by norm_num) (by norm_num) (by norm_num) hc
  have h := hi (by
    intro t ht
    have hpow (p : ℝ) : ENNReal.ofReal (t ^ (-p)) = ((ENNReal.ofReal t)^p)⁻¹ := by
      rw [Real.rpow_neg ht.le,ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos ht _),
        ENNReal.ofReal_rpow_of_pos ht]
    have hpos (p : ℝ) : (ENNReal.ofReal t)^p ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr ht) ENNReal.ofReal_ne_top).ne'
    have hfin : (ENNReal.ofReal t)^(2:ℝ) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    rw [hpow,hpow]
    by_cases h : ENNReal.ofReal (c*t) < 1
    · apply le_add_right
      simp only [h,ofPred_true,Measure.restrict_univ,lintegral_const,
        measure_univ,mul_one,ENNReal.rpow_one]
      rw [← div_eq_mul_inv,ENNReal.le_div_iff_mul_le
        (Or.inl (ENNReal.ofReal_pos.mpr ht).ne') (Or.inl ENNReal.ofReal_ne_top),mul_comm]
      exact h₁ _
    · apply le_add_left
      simp only [not_lt.mp h,ofPred_true,Measure.restrict_univ,ENNReal.one_rpow,lintegral_const,
        measure_univ,mul_one]
      rw [← div_eq_mul_inv,ENNReal.le_div_iff_mul_le (Or.inl (hpos _)) (Or.inl hfin),mul_comm]
      exact h₂ _)
  norm_num at h
  simp only [show ∀ x : ℝ, 3/2*x/(1/2) = 3*x from fun x => by ring] at h
  exact h
theorem interpolation_limit {f : ι → Lp F 2 μ} {a : ι → ℝ≥0∞} {b : ℝ}
    (h₁ : ∀ i, ∀ r : ℝ≥0∞, r * μ {y | r < ‖f i y‖ₑ} ≤ a i)
    (ha : Tendsto a L (𝓝 0)) (hb : ∀ i, ‖f i‖ ≤ b) :
    Tendsto (fun i => eLpNorm (f i) (3/2) μ) L (𝓝 0) := by
  let B := (ENNReal.ofReal b)^(2:ℝ)
  have hf : B ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have h₂ (i : ι) (r : ℝ≥0∞) : r^(2:ℝ) * μ {y | r < ‖f i y‖ₑ} ≤ B := by
    have h := Lp.mul_meas_ge_le_pow_eNorm' (f i) (by norm_num) (by norm_num) r
    rw [ENNReal.toReal_ofNat] at h
    exact (mul_le_mul_of_nonneg_left (measure_mono (show {y | r < ‖f i y‖ₑ} ⊆ {y | r ≤ ‖f i y‖ₑ} from
      fun x hx => (show r < ‖f i x‖ₑ from hx).le)) zero_le).trans
      (h.trans (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hb i)) (by norm_num)))
  have hl : Tendsto (fun i => ∫⁻ y, ‖f i y‖ₑ ^ (3/2:ℝ) ∂μ) L (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have h₀ : Tendsto (fun c : ℝ => ENNReal.ofReal (3*c^(1/2:ℝ)) * B) (𝓝[>] 0) (𝓝 0) := by
      have h : Tendsto (fun c : ℝ => 3*c^(1/2:ℝ)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow (by norm_num : (2:ℝ)⁻¹ ≠ 0)] using ((show Continuous (fun c : ℝ => 3*c^(1/2:ℝ)) by fun_prop).continuousAt
          (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
      simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h) (Or.inr hf)
    obtain ⟨c,hc,hc'⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ c in 𝓝[>] (0:ℝ), c ∈ Ioi 0).and
      (h₀.eventually (gt_mem_nhds hε))).exists
    have htop : Tendsto (fun i => ENNReal.ofReal (3*c^(-(1/2):ℝ)) * a i +
        ENNReal.ofReal (3*c^(1/2:ℝ)) * B) L (𝓝 (ENNReal.ofReal (3*c^(1/2:ℝ)) * B)) := by
      simpa using (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (3*c^(-(1/2):ℝ)))
        ha (Or.inr ENNReal.ofReal_ne_top)).add (tendsto_const_nhds (x := ENNReal.ofReal (3*c^(1/2:ℝ)) * B))
    filter_upwards [htop.eventually (gt_mem_nhds hc')] with i hi
    exact (interpolation (Lp.aestronglyMeasurable (f i)) (h₁ i) (h₂ i) hc).trans hi.le
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (3/2:ℝ≥0∞) ≠ 0)
    (ENNReal.div_ne_top (by norm_num) (by norm_num)) (Lp.aestronglyMeasurable (f _))]
  norm_num [ENNReal.toReal_div]
  simpa [ENNReal.zero_rpow_of_pos (by norm_num : (3/2:ℝ)⁻¹ > 0)] using hl.ennrpow_const (3/2:ℝ)⁻¹

end Dar.MixedDerivative
