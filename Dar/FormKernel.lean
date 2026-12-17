module

public import TauCeti.Analysis.Convolution.Commutator
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

/-!
# Uniform commutator bounds in a chart

For the derivative of a normalized dilation the first absolute
moment is independent of the scale. This compensates the derivative
in the commutator with multiplication by a Lipschitz coefficient.
-/

open MeasureTheory Module
open scoped NNReal ENNReal

namespace Dar.Forms.Kernel

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]

def dilate (ρ : E → ℝ) (r : ℝ) : E → ℝ := r ^ finrank ℝ E • (fun x => ρ (r • x))

def directional (ρ : E → ℝ) (v x : E) : ℝ := fderiv ℝ ρ x v

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem directional_dilate (ρ : E → ℝ) (v x : E) (r : ℝ) :
    directional (dilate ρ r) v x = r ^ finrank ℝ E * (r * directional ρ v (r • x)) := by
  unfold directional dilate
  rw [fderiv_const_smul_field,Pi.smul_apply,fderiv_comp_smul (f := ρ) r]
  rfl

def moment (ρ : E → ℝ) (v : E) : ℝ≥0∞ := ∫⁻ x, ‖x‖ₑ * ‖directional ρ v x‖ₑ ∂μ

theorem moment_dilate (ρ : E → ℝ) (v : E) {r : ℝ} (hr : 0 < r) :
    moment μ (dilate ρ r) v = moment μ ρ v := by
  let f := fun x : E => ‖x‖ₑ * ‖directional ρ v x‖ₑ
  have he (x : E) : ‖x‖ₑ * ‖directional (dilate ρ r) v x‖ₑ =
      ENNReal.ofReal (r ^ finrank ℝ E) * f (r • x) := by
    unfold f
    rw [directional_dilate,eNorm_mul,eNorm_mul,eNorm_smul,Real.eNorm_of_nonneg
      (pow_nonneg hr.le _)]
    ring
  have hm : (∫⁻ x, f (r • x) ∂μ) = (ENNReal.ofReal (r ^ finrank ℝ E))⁻¹ *
      ∫⁻ x, f x ∂μ := by
    calc
      _ = ∫⁻ y, f y ∂Measure.map (fun x => r • x) μ :=
        (lintegral_map_equiv f (Homeomorph.smul (Units.mk0 r hr.ne')).toMeasurableEquiv).symm
      _ = _ := by
        rw [Measure.map_addHaar_smul μ hr.ne',lintegral_smul_measure,
          abs_of_pos (by positivity),ENNReal.ofReal_inv_of_pos (by positivity)]
        rfl
  unfold moment
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hm,← mul_assoc,
    ENNReal.mul_inv_cancel (by positivity) ENNReal.ofReal_ne_top,one_mul]

variable {ρ : E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_directional (hρ : ContDiff ℝ 1 ρ) (v : E) : Continuous (directional ρ v) :=
  (hρ.continuous_fderiv one_ne_zero).clm_apply continuous_const

omit [FiniteDimensional ℝ E] in
theorem moment_lt_top (hρ : ContDiff ℝ 1 ρ) (hs : HasCompactSupport ρ) (v : E) :
    moment μ ρ v < ∞ := by
  have hi : Integrable (fun x => ‖x‖ * ‖directional ρ v x‖) μ :=
    (continuous_norm.mul (continuous_directional hρ v).norm).integrable_of_hasCompactSupport
      ((hs.fderiv_apply (𝕜 := ℝ) v).norm.mul_left)
  simpa [moment,hasFiniteIntegral_def,eNorm_mul] using hi.hasFiniteIntegral

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → ℝ} {K : ℝ≥0} {g : E → F}

/-- The bound holds at every scale, including for the Lipschitz
coefficients obtained by reflection in a boundary chart. -/
theorem commutator_le (hρ : ContDiff ℝ 1 ρ) (v : E) {r : ℝ} (hr : 0 < r)
    (hf : LipschitzWith K f) (hg : AEStronglyMeasurable g μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x => ∫ t, (f (x-t) - f x) • directional (dilate ρ r) v t • g (x-t) ∂μ) p μ ≤
      K * moment μ ρ v * eLpNorm g p μ := by
  have hd : ContDiff ℝ 1 (dilate ρ r) := by
    change ContDiff ℝ 1 (fun x => r ^ finrank ℝ E • ρ (r • x))
    fun_prop
  have : μ.IsNegInvariant := by
    constructor
    simpa [abs_pow] using! Measure.map_addHaar_smul μ (show (-1 : ℝ) ≠ 0 by norm_num)
  rw [← moment_dilate μ ρ v hr]
  exact eLpNorm_integral_sub_smul_smul_le hf
    (continuous_directional hd v).aestronglyMeasurable hg hp

end

end Dar.Forms.Kernel
