module

public import Dar.MixedSmooth

@[expose] public section

open Set MeasureTheory Filter Topology ContinuousLinearMap TauCeti SchwartzMap
open scoped RealInnerProductSpace Convolution ENNReal NNReal SchwartzMap LineDeriv ContDiff

namespace Dar.MixedDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-!
# Real functions in the complex estimate

The complex inclusion is isometric. The identity for the second
derivative therefore preserves all the norms used in the estimate.
-/

namespace Localized

variable {u : E → ℝ}

noncomputable def test (h : Localized u) (ρ : ContDiffBump (0 : E)) : 𝓢(E,ℂ) :=
  ((h.smooth_compact ρ).comp_left (g := Complex.ofRealCLM) (map_zero _)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (h.smooth ρ))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem complex_deriv {g : E → ℝ} (hg : Differentiable ℝ g) (x v : E) :
    fderiv ℝ (Complex.ofRealCLM ∘ g) x v = Complex.ofRealCLM (slope g v x) := by
  rw [(Complex.ofRealCLM.hasFDerivAt.comp x (hg x).hasFDerivAt).fderiv]
  rfl

theorem test_first (h : Localized u) (ρ : ContDiffBump (0 : E)) (w : E) :
    ((∂_{w} (h.test ρ) : 𝓢(E,ℂ)) : E → ℂ) = Complex.ofRealCLM ∘ slope (smoothen ρ u) w := by
  funext x
  rw [lineDerivOp_apply_eq_fderiv]
  exact complex_deriv ((h.smooth ρ).differentiable (by simp)) _ _

theorem test_second (h : Localized u) (ρ : ContDiffBump (0 : E)) (v w : E) :
    ((∂_{v} (∂_{w} (h.test ρ)) : 𝓢(E,ℂ)) : E → ℂ) = Complex.ofRealCLM ∘ smoothen ρ (partial₂ u v w) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ (smoothen ρ u)) := (h.smooth ρ).fderiv_right (by simp)
  have hg : Differentiable ℝ (slope (smoothen ρ u) w) :=
    (hd.differentiable (by norm_num)).clm_apply (differentiable_const w)
  funext x
  rw [lineDerivOp_apply_eq_fderiv,h.test_first,complex_deriv hg,h.second_smoothen]
  rfl

theorem test_norm (h : Localized u) (ρ : ContDiffBump (0 : E)) (v w : E) (p : ℝ≥0∞) :
    eLpNorm (entry v w (h.test ρ)) p volume =
      eLpNorm (smoothen ρ (partial₂ u v w)) p volume := by
  unfold entry
  rw [eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ _ _),h.test_second]
  have hc : Continuous (smoothen ρ (partial₂ u v w)) :=
    (ρ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) ρ.contDiff_normed
      ((h.mem v w 1).locallyIntegrable le_rfl) (n := ⊤)).continuous
  exact eLpNorm_congr_norm_ae (Complex.ofRealCLM.continuous.comp hc).aestronglyMeasurable
    hc.aestronglyMeasurable (Eventually.of_forall fun x => Complex.norm_real _)

theorem test_bound (h : Localized u) (ρ : ContDiffBump (0 : E)) (v w : E)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    eLpNorm (entry v w (h.test ρ)) p volume ≤ eLpNorm (partial₂ u v w) p volume := by
  rw [h.test_norm]
  exact eLpNorm_normed_convolution_le hp ρ (h.mem v w p)

end Localized

end Dar.MixedDerivative
