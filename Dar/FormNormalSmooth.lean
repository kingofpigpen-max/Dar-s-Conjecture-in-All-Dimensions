module

public import Dar.FormPatchKernel

@[expose] public section

/-!
# Reduction of the smooth energy inequality to local estimates

The local comparison test is independent of the input field.
No choice of harmonic representatives is needed.
-/

open Module Metric Filter TauCeti Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

open Vanishing

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {n k : ℕ} [Fact (finrank ℝ W = n+1+1)]
  {o : Orientation ℝ W (Fin (n+1+1))} {H Z : W → ℝ} {t p : ℝ} {e : Plane n}
  {A : Opens (RadialSphere W)} (U : ChartCover o (Z-H) (H + p • (Z-H)) t e)
  (hH : Support H) (hZ : Support Z) (hs : SmoothAway H) (hz : SmoothAway Z)
  (ht : 0 < t) (hA : ∀ u, 0 < onSphere (Z-H) u → u ∈ A) (hp : p ∈ Icc (0 : ℝ) 1)
  (φ : ContDiffBump (0 : Plane n))

variable [NeZero n]

include hs hz in
theorem normal_estimate_of_patches
    (hr : ∀ u, onSphere (Z-H) u = 0 → mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere (Z-H)) u ≠ 0)
    (he : ‖e‖ = 1)
    (h : ∀ t (ht : 0 < t) p (hp : p ∈ Icc (0 : ℝ) 1)
      (U : ChartCover o (Z-H) (H + p • (Z-H)) t e),
        (∀ u, onSphere (Z-H) u = t → GoodLevel o H Z p u) →
        ∀ i, U.Estimate hH hZ ht hA hp φ k i)
    {S : Set (RadialSphere W)} (hc : IsCompact S)
    (hi : ∀ u ∈ S, 0 < onSphere (Z-H) u) :
    ∃ T : Set (RadialSphere W), IsCompact T ∧ S ⊆ T ∧
      (∀ u ∈ T, 0 < onSphere (Z-H) u) ∧
      ∀ η : closedForms (𝓡 (n+1)) A (k+1),
        normalMinimum o (Z-H) Z S (periodMap A n k η) ≤
          ENNReal.ofReal (normalAction o (Z-H) H T (normalVector η)) := by
  refine normal_estimate_of_smoothing o hH hZ hA hr (Eventually.of_forall ?_) hc hi
  intro t ht p hp hg
  obtain ⟨U⟩ := chartCover_exists o he hH hZ hs hz hp ht hg
  exact U.smoothing_of_estimates hH hZ hs hz ht hA hp φ hg (h t ht p hp U hg)

end

end Dar.Forms.Projective.Pole
