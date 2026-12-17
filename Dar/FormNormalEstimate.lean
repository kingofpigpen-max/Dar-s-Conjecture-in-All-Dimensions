module

public import Dar.FormMirrorGlobal

@[expose] public section

/-!
# Comparison on smooth normal domains

For a compact subset of the positive region the larger compact set
is independent of the cohomology class and the representative.
-/

open Module Metric Filter TauCeti Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

open Vanishing

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {n k : ℕ} [Fact (finrank ℝ W = n+1+1)]
  [NeZero n] (o : Orientation ℝ W (Fin (n+1+1))) {H Z : W → ℝ}
  {A : Opens (RadialSphere W)}

theorem normal_estimate (hH : Support H) (hZ : Support Z) (hs : SmoothAway H)
    (hz : SmoothAway Z) (hA : ∀ u, 0 < onSphere (Z-H) u → u ∈ A)
    (hr : ∀ u, onSphere (Z-H) u = 0 → mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere (Z-H)) u ≠ 0)
    {S : Set (RadialSphere W)} (hc : IsCompact S)
    (hi : ∀ u ∈ S, 0 < onSphere (Z-H) u) :
    ∃ T : Set (RadialSphere W), IsCompact T ∧ S ⊆ T ∧
      (∀ u ∈ T, 0 < onSphere (Z-H) u) ∧
      ∀ η : closedForms (𝓡 (n+1)) A (k+1),
        normalMinimum o (Z-H) Z S (periodMap A n k η) ≤
          ENNReal.ofReal (normalAction o (Z-H) H T (normalVector η)) := by
  let φ : ContDiffBump (0 : Plane n) := ⟨1,2,zero_lt_one,by norm_num⟩
  refine normal_estimate_of_patches hH hZ hs hz hA φ hr
    ((LocalChart.coordsBasis n).norm_eq_one 0) ?_ hc hi
  exact fun _ ht _ hp U hg i => U.estimate hH hZ hs hz ht hA hp φ i hg rfl

end

end Dar.Forms.Projective.Pole
