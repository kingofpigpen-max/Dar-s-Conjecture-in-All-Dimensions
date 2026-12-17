module

public import Dar.FormMollify
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# The paired commutator

The derivative of a centered even kernel is odd. Moving the resulting
convolution across the pairing leaves only the commutator with a
coefficient. This bound involves no derivatives of the inputs.
-/

open MeasureTheory Module ContinuousLinearMap
open scoped NNReal ENNReal Convolution RealInnerProductSpace

namespace Dar.Forms.Kernel

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [Measure.IsAddHaarMeasure μ] {g y f : E → ℝ} {K : ℝ≥0}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem odd_directional {ρ : E → ℝ} (he : ∀ x, ρ (-x) = ρ x) (v x : E) :
    directional ρ v (-x) = -directional ρ v x := by
  have h := fderiv_comp_smul (f := ρ) (x := x) (-1 : ℝ)
  simp only [neg_one_smul,he] at h
  unfold directional
  rw [h]
  simp

/-- Fubini for an odd compactly supported kernel. -/
theorem skew_kernel {κ : E → ℝ} (hκ : Continuous κ) (hs : HasCompactSupport κ)
    (ho : ∀ x, κ (-x) = -κ x) (hg : Integrable g μ) (hy : Integrable y μ) :
    Integrable (fun x => (κ ⋆[lsmul ℝ ℝ, μ] g) x * y x) μ ∧
    (∫ x, (κ ⋆[lsmul ℝ ℝ, μ] g) x * y x ∂μ) =
      -∫ x, (κ ⋆[lsmul ℝ ℝ, μ] y) x * g x ∂μ := by
  obtain ⟨C,_,hb⟩ := (hs.isCompact_range hκ).isBounded.exists_pos_norm_le
  have hi : Integrable (fun z : E × E => κ (z.1 - z.2) * (y z.1 * g z.2)) (μ.prod μ) :=
    (hy.mul_prod hg).bdd_mul (hκ.comp continuous_sub).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => hb _ (Set.mem_range_self _))
  have hl (x : E) : (κ ⋆[lsmul ℝ ℝ, μ] g) x * y x =
      ∫ t, κ (x - t) * (y x * g t) ∂μ := by
    rw [convolution_eq_swap,← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => by
      simp only [lsmul_apply,smul_eq_mul]; ring)
  constructor
  · simp_rw [hl]
    exact hi.integral_prod_left
  · simp_rw [hl]
    rw [integral_integral_swap (f := fun x t => κ (x-t) * (y x * g t)) hi,← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [convolution_eq_swap,← integral_mul_const,← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← neg_sub t x,ho]
    simp only [lsmul_apply,smul_eq_mul]
    ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
private theorem abs_pair (hg : MemLp g 2 μ) (hy : MemLp y 2 μ) :
    |∫ x, g x * y x ∂μ| ≤ (eLpNorm g 2 μ).toReal * (eLpNorm y 2 μ).toReal := by
  have h := abs_real_inner_le_norm (hg.toLp g) (hy.toLp y)
  rw [Lp.norm_toLp,Lp.norm_toLp,L2.inner_def] at h
  have he : (∫ x, ⟪hg.toLp g x,hy.toLp y x⟫ ∂μ) = ∫ x, g x * y x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp,hy.coeFn_toLp] with x h1 h2
    rw [h1,h2,Real.inner_apply,mul_comm]
  rwa [he] at h

variable [HasContDiffBump E] (φ : ContDiffBump (0 : E)) {r : ℝ} (hr : 0 < r)

def diffSmooth (v : E) (g : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ (mollify μ φ hr g) x v

theorem skew_diffSmooth (v : E) (hg : Integrable g μ) (hy : Integrable y μ) :
    Integrable (fun x => diffSmooth μ φ hr v g x * y x) μ ∧
    (∫ x, diffSmooth μ φ hr v g x * y x ∂μ) =
      -∫ x, diffSmooth μ φ hr v y x * g x ∂μ := by
  let ρ := (rescale φ hr).normed μ
  have hρ : ContDiff ℝ 1 ρ := (rescale φ hr).contDiff_normed
  have hs : HasCompactSupport ρ := (rescale φ hr).hasCompactSupport_normed
  have he : ∀ x, ρ (-x) = ρ x := fun x => by
    simp only [ρ,ContDiffBump.normed_def,ContDiffBump.neg]
  simp only [diffSmooth,mollify,← show ρ = (rescale φ hr).normed μ from rfl]
  simp_rw [derivative_convolution μ hρ hs hg.locallyIntegrable,
    derivative_convolution μ hρ hs hy.locallyIntegrable]
  exact skew_kernel μ (continuous_directional hρ v) (hs.fderiv_apply (𝕜 := ℝ) v)
    (odd_directional he v) hg hy

theorem continuous_diffSmooth (v : E) (hg : Integrable g μ) :
    Continuous (diffSmooth μ φ hr v g) := by
  have hd : ContDiff ℝ 1 (mollify μ φ hr g) :=
    (rescale φ hr).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (rescale φ hr).contDiff_normed hg.locallyIntegrable
  exact (hd.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Paired form of the uniform bound, for compactly localized data. -/
theorem paired_commutator (v : E) (hf : LipschitzWith K f)
    (hg : MemLp g 2 μ) (hy : MemLp y 2 μ)
    (hg' : Integrable g μ) (hy' : Integrable y μ)
    (hfg : Integrable (fun x => f x * g x) μ)
    (hfy : Integrable (fun x => f x * y x) μ) :
    |(∫ x, diffSmooth μ φ hr v g x * (f x * y x) ∂μ) +
      (∫ x, diffSmooth μ φ hr v y x * (f x * g x) ∂μ)| ≤
      (K : ℝ) * (moment μ (φ.normed μ) v).toReal *
        (eLpNorm g 2 μ).toReal * (eLpNorm y 2 μ).toReal := by
  let R := fun x => diffSmooth μ φ hr v (fun t => f t * g t) x -
    f x * diffSmooth μ φ hr v g x
  have he : eLpNorm R 2 μ ≤ K * moment μ (φ.normed μ) v * eLpNorm g 2 μ :=
    mollify_commutator μ φ hr v hf (by norm_num) hg
  have hm : moment μ (φ.normed μ) v < ∞ :=
    moment_lt_top μ φ.contDiff_normed φ.hasCompactSupport_normed _
  have hne : (K : ℝ≥0∞) * moment μ (φ.normed μ) v * eLpNorm g 2 μ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hm.ne) hg.eLpNorm_ne_top
  have hR : MemLp R 2 μ := he.trans_lt (lt_top_iff_ne_top.mpr hne)
  obtain ⟨hi,hs⟩ := skew_diffSmooth μ φ hr v hfg hy'
  have hi' := (skew_diffSmooth μ φ hr v hg' hfy).1
  have h := abs_pair μ hR hy
  have hsub : (∫ x, R x * y x ∂μ) =
      (∫ x, diffSmooth μ φ hr v (fun t => f t * g t) x * y x ∂μ) -
      ∫ x, diffSmooth μ φ hr v g x * (f x * y x) ∂μ := by
    rw [← integral_sub hi hi']
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by unfold R; ring)
  rw [hsub,hs,sub_eq_add_neg,← neg_add,abs_neg,add_comm] at h
  apply h.trans
  have h' := ENNReal.toReal_mono hne he
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.coe_toReal] at h'
  exact mul_le_mul_of_nonneg_right h' ENNReal.toReal_nonneg

end

end Dar.Forms.Kernel
