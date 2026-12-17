module

public import Dar.FormKernel
public import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

@[expose] public section

/-!
# Mollification of a first-order system

Normalized bumps with a fixed ratio of the two radii both approximate
the identity in the norm and satisfy a uniform derivative commutator
bound. Both assertions hold for the same family of operators.
-/

open Filter MeasureTheory Module ContinuousLinearMap
open scoped NNReal ENNReal Convolution Topology

namespace Dar.Forms.Kernel

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → ℝ} {K : ℝ≥0} {g : E → F}

/-- Differentiation of the convolution differentiates the kernel. -/
theorem derivative_convolution {ρ : E → ℝ} (hρ : ContDiff ℝ 1 ρ) (hs : HasCompactSupport ρ)
    (hg : LocallyIntegrable g μ) (v x : E) :
    fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] g) x v = (directional ρ v ⋆[lsmul ℝ ℝ, μ] g) x := by
  let B : ℝ →L[ℝ] F →L[ℝ] F := lsmul ℝ ℝ
  have hi := (hs.fderiv ℝ).convolutionExists_left (B.precompL E)
    (hρ.continuous_fderiv one_ne_zero) hg x
  rw [(hs.hasFDerivAt_convolution_left B hρ hg x).fderiv,convolution_def,
    ContinuousLinearMap.integral_apply hi.integrable]
  rfl

variable [HasContDiffBump E]

/-- Rescale a centered bump by multiplying its argument by `r`. -/
def rescale (φ : ContDiffBump (0 : E)) {r : ℝ} (hr : 0 < r) : ContDiffBump (0 : E) where
  rIn := φ.rIn / r
  rOut := φ.rOut / r
  rIn_pos := div_pos φ.rIn_pos hr
  rIn_lt_rOut := (div_lt_div_iff_of_pos_right hr).mpr φ.rIn_lt_rOut

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rescale_apply (φ : ContDiffBump (0 : E)) {r : ℝ} (hr : 0 < r) (x : E) :
    rescale φ hr x = φ (r • x) := by
  rw [ContDiffBump.apply,ContDiffBump.apply,sub_zero,sub_zero,smul_smul]
  simp only [rescale,div_div_div_cancel_right₀ hr.ne']
  rw [inv_div,div_eq_mul_inv r,mul_comm r]

theorem normed_rescale (φ : ContDiffBump (0 : E)) {r : ℝ} (hr : 0 < r) :
    (rescale φ hr).normed μ = dilate (φ.normed μ) r := by
  funext x
  simp only [ContDiffBump.normed_def,dilate,Pi.smul_apply,rescale_apply]
  rw [Measure.integral_comp_smul_of_nonneg μ φ r (hR := hr.le)]
  simp [smul_eq_mul,div_eq_mul_inv,mul_comm,mul_left_comm]

def mollify (φ : ContDiffBump (0 : E)) {r : ℝ} (hr : 0 < r) (a : E → F) : E → F :=
  (rescale φ hr).normed μ ⋆[lsmul ℝ ℝ, μ] a

/-- The derivative commutator for each scalar coefficient of a
first-order system. The right hand side does not involve the scale. -/
theorem mollify_commutator (φ : ContDiffBump (0 : E)) {r : ℝ} (hr : 0 < r) (v : E)
    (hf : LipschitzWith K f) {p : ℝ≥0∞} (hp : 1 ≤ p) (hg : MemLp g p μ) :
    eLpNorm (fun x => fderiv ℝ (mollify μ φ hr (fun y => f y • g y)) x v -
      f x • fderiv ℝ (mollify μ φ hr g) x v) p μ ≤
      K * moment μ (φ.normed μ) v * eLpNorm g p μ := by
  let ρ := (rescale φ hr).normed μ
  have hρ : ContDiff ℝ 1 ρ := (rescale φ hr).contDiff_normed
  have hs : HasCompactSupport ρ := (rescale φ hr).hasCompactSupport_normed
  have hd : HasCompactSupport (directional ρ v) := hs.fderiv_apply (𝕜 := ℝ) v
  have hgi := hg.locallyIntegrable hp
  have hfg := hgi.continuous_smul hf.continuous
  have hc := continuous_directional hρ v
  have h1 := hd.convolutionExists_left (lsmul ℝ ℝ) hc hfg
  have h2 := hd.convolutionExists_left (lsmul ℝ ℝ) hc hgi
  have he (x : E) :
      fderiv ℝ (mollify μ φ hr (fun y => f y • g y)) x v -
        f x • fderiv ℝ (mollify μ φ hr g) x v =
      ∫ t, (f (x-t) - f x) • directional ρ v t • g (x-t) ∂μ := by
    unfold mollify
    rw [derivative_convolution μ hρ hs hfg,derivative_convolution μ hρ hs hgi]
    exact convolution_smul_sub_smul_convolution (h1 x) (h2 x)
  simp_rw [he]
  unfold ρ
  rw [normed_rescale]
  exact commutator_le μ φ.contDiff_normed v hr hf hg.aestronglyMeasurable hp

theorem mollify_tendsto [CompleteSpace F] (φ : ContDiffBump (0 : E))
    {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (ht : Tendsto r atTop atTop)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hg : MemLp g p μ) :
    Tendsto (fun i => eLpNorm (mollify μ φ (hr i) g - g) p μ) atTop (𝓝 0) := by
  apply TauCeti.tendsto_eLpNorm_normed_convolution_sub hp _ hg
    (phi := fun i => rescale φ (hr i))
  exact tendsto_const_nhds.div_atTop ht

end

end Dar.Forms.Kernel
