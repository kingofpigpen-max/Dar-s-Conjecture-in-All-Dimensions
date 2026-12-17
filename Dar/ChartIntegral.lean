module

public import Dar.ChartReference

@[expose] public section

/-!
# Integration on a section chart
-/

open Set MeasureTheory
open scoped ENNReal

namespace Dar.Boundary.Chart

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {φ : X → Y} {A B : Set X} {η : Measure X} {μ : Measure Y} {f : X → ℝ}

theorem ChartRep.restrict_image (h : ChartRep η φ A μ f)
    (hφ : Measurable φ) (hB : MeasurableSet B) (hsub : B ⊆ A) :
    μ.restrict (φ '' B) =
      ((η.restrict B).withDensity (fun x => ENNReal.ofReal (f x))).map φ := by
  ext s hs
  rw [Measure.restrict_apply hs,← image_preimage_inter,
    h _ ((hφ hs).inter hB) (inter_subset_right.trans hsub),Measure.map_apply hφ hs,
    ← restrict_withDensity hB,Measure.restrict_apply (hφ hs)]

theorem ChartRep.integral (h : ChartRep η φ A μ f) (hφ : Measurable φ)
    (hf : Measurable f) (hB : MeasurableSet B) (hsub : B ⊆ A)
    {q : Y → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ v in φ '' B, q v ∂μ) = ∫⁻ u in B, q (φ u) * ENNReal.ofReal (f u) ∂η := by
  rw [h.restrict_image hφ hB hsub,lintegral_map hq hφ,
    lintegral_withDensity_eq_lintegral_mul _ (g := fun x => q (φ x)) hf.ennreal_ofReal (hq.comp hφ)]
  exact lintegral_congr fun x => mul_comm _ _

end Dar.Boundary.Chart
