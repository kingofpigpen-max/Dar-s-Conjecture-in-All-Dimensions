module

public import Dar.MixedLimit
public import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
public import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
public import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

@[expose] public section

open Set MeasureTheory Filter Topology ContinuousLinearMap TauCeti SchwartzMap
open scoped RealInnerProductSpace Convolution ENNReal NNReal SchwartzMap LineDeriv ContDiff

namespace Dar.MixedDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-!
# Smooth approximation of localized potentials

Mollification of a compactly supported potential with Lipschitz
gradient commutes with both derivatives. The outer derivative is a
directional derivative, defined up to a null set.
-/

structure Localized (u : E → ℝ) : Prop where
  compact : HasCompactSupport u
  diff : Differentiable ℝ u
  lip : ∃ L, LipschitzWith L u
  deriv : ∃ M, LipschitzWith M (fderiv ℝ u)

noncomputable def slope (u : E → ℝ) (w x : E) := fderiv ℝ u x w
noncomputable def partial₂ (u : E → ℝ) (v w x : E) := lineDeriv ℝ (slope u w) x v
noncomputable def smoothen (ρ : ContDiffBump (0 : E)) (u : E → ℝ) :=
  ρ.normed volume ⋆[lsmul ℝ ℝ, volume] u

namespace Localized

variable {u : E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem first_lip (h : Localized u) (w : E) : ∃ M, LipschitzWith M (slope u w) := by
  obtain ⟨M,hm⟩ := h.deriv
  exact ⟨_,((ContinuousLinearMap.apply ℝ ℝ w).lipschitzWith.comp hm)⟩

theorem mem (h : Localized u) (v w : E) (p : ℝ≥0∞) : MemLp (partial₂ u v w) p volume := by
  obtain ⟨_,hm⟩ := h.first_lip w
  have hc : HasCompactSupport (slope u w) :=
    (h.compact.fderiv ℝ).comp_left (g := fun T : E →L[ℝ] ℝ => T w) rfl
  exact hm.memLp_lineDeriv_of_hasCompactSupport hc v

theorem smooth (h : Localized u) (ρ : ContDiffBump (0 : E)) :
    ContDiff ℝ ∞ (smoothen ρ u) :=
  ρ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
    ρ.contDiff_normed h.diff.continuous.locallyIntegrable

theorem smooth_compact (h : Localized u) (ρ : ContDiffBump (0 : E)) :
    HasCompactSupport (smoothen ρ u) :=
  ρ.hasCompactSupport_normed.convolution (lsmul ℝ ℝ) h.compact

theorem first_smoothen (h : Localized u) (ρ : ContDiffBump (0 : E)) (w : E) :
    slope (smoothen ρ u) w = smoothen ρ (slope u w) := by
  obtain ⟨_,hl⟩ := h.lip
  funext x
  unfold slope smoothen
  rw [hl.fderiv_normed_convolution_apply]
  rw [show (fun y => lineDeriv ℝ u y w) = (fun y => fderiv ℝ u y w) from
    funext fun y => (h.diff y).lineDeriv_eq_fderiv]

theorem second_smoothen (h : Localized u) (ρ : ContDiffBump (0 : E)) (v w : E) :
    slope (slope (smoothen ρ u) w) v = smoothen ρ (partial₂ u v w) := by
  rw [h.first_smoothen]
  obtain ⟨_,hl⟩ := h.first_lip w
  funext x
  exact hl.fderiv_normed_convolution_apply ρ x v

end Localized

end Dar.MixedDerivative
