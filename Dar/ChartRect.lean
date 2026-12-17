module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

/-!
# Reconstruction on a countable union of rectangles

The rectangles need not be disjoint. Agreement of the restrictions on
each rectangle gives agreement on their union.
-/

open Set MeasureTheory
open scoped ENNReal

namespace Dar.Boundary.Chart

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem chart_rect (η : Measure X) [SFinite η] (σ : Measure Y) [SFinite σ]
    (μ : Measure (X × Y)) [IsFiniteMeasure μ]
    (A : ℕ → Set X) (B : ℕ → Set Y) (g : X × Y → ℝ≥0∞)
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i)) (hg : Measurable g)
    (hμ : ∀ᵐ z ∂μ, z ∈ ⋃ i, A i ×ˢ B i)
    (h : ∀ i D E, MeasurableSet D → MeasurableSet E → D ⊆ A i → E ⊆ B i →
      μ (D ×ˢ E) = ∫⁻ y in E, ∫⁻ x in D, g (x,y) ∂η ∂σ) :
    μ = ((η.prod σ).restrict (⋃ i, A i ×ˢ B i)).withDensity g := by
  have hu := MeasurableSet.iUnion fun i => (hA i).prod (hB i)
  rw [← restrict_withDensity hu]
  refine (Measure.restrict_eq_self_of_ae_mem hμ).symm.trans ?_
  rw [Measure.restrict_iUnion_congr]
  intro i
  apply Measure.ext_prod
  intro D E hD hE
  rw [Measure.restrict_apply (hD.prod hE),Measure.restrict_apply (hD.prod hE),
    prod_inter_prod,withDensity_apply g ((hD.inter (hA i)).prod (hE.inter (hB i))),
    setLIntegral_prod_symm g hg.aemeasurable]
  exact h i _ _ (hD.inter (hA i)) (hE.inter (hB i)) inter_subset_right inter_subset_right

end Dar.Boundary.Chart
