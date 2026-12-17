module

public import Dar.PolarAngular

@[expose] public section

/-!
# Comparison on closed sets

A bound on closed sets of directions extends to all Borel sets by
regularity. Finiteness here follows from the upper radial estimate.
-/

open MeasureTheory Set Metric ConvexBody Convex TauCeti Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Rolling
open Competitor

variable {n : ℕ} {K : ConvexBody (E n)}


theorem angular_finite [Nonempty (Fin n)] (hK : (0 : E n) ∈ interior (K : Set (E n))) :
    IsFiniteMeasure (MA K).toSphere := by
  obtain ⟨a,b,_,_,h⟩ := angular_MA hK
  exact ⟨lt_of_le_of_lt (h univ isClosed_univ).2
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩

private theorem divide_comparison {x y z : ℝ≥0∞} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : x ≤ ENNReal.ofReal b * z) (hy : ENNReal.ofReal a * z ≤ y) :
    ENNReal.ofReal (a / b) * x ≤ y := by
  apply le_trans (mul_le_mul_right hx _)
  rw [← mul_assoc,← ENNReal.ofReal_mul (div_pos ha hb).le,div_mul_cancel₀ _ hb.ne']
  exact hy

theorem angular_compare_aux {Z : ConvexBody (E n)} {c : ℝ}
    (hK : (0 : E n) ∈ interior (K : Set (E n))) (hZ : (0 : E n) ∈ interior (Z : Set (E n)))
    [Nonempty (Fin n)] (hc : 0 < c)
    (h : ENNReal.ofReal c • areaMeasure (n-1) Z ≤ areaMeasure (n-1) K)
    (surface_bound : ∀ X : ConvexBody (E n), (0 : E n) ∈ interior (X : Set (E n)) →
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ s : Set (U n), IsClosed s →
        ENNReal.ofReal a * (volume : Measure (E n)).toSphere (reverseRadialGaussImage X s) ≤
          areaMeasure (n-1) X s ∧ areaMeasure (n-1) X s ≤
        ENNReal.ofReal b * (volume : Measure (E n)).toSphere (reverseRadialGaussImage X s)) :
    ∃ d : ℝ, 0 < d ∧ ENNReal.ofReal d • MA Z ≤ MA K := by
  obtain ⟨a,_,ha,_,h₁⟩ := angular_MA hK
  obtain ⟨_,b,_,hb,h₂⟩ := angular_MA hZ
  obtain ⟨_,B,_,hB,h₃⟩ := surface_bound K hK
  obtain ⟨A,_,hA,_,h₄⟩ := surface_bound Z hZ
  let d := (a/B) * (c * (A/b))
  have hd : 0 < d := by unfold d; positivity
  have := angular_finite hK
  have := angular_finite hZ
  refine ⟨d,hd,lift_comparison hK hZ ?_⟩
  have hborel (s : Set (U n)) (hs : IsClosed s) :
      (ENNReal.ofReal d • (MA Z).toSphere) s ≤ (MA K).toSphere s := by
    have h₅ := divide_comparison hA hb (h₂ s hs).2 (h₄ s hs).1
    have h₆ := divide_comparison ha hB (h₃ s hs).2 (h₁ s hs).1
    simp only [smul_apply, smul_eq_mul,d, ENNReal.ofReal_mul (div_pos ha hB).le,
      ENNReal.ofReal_mul hc.le,mul_assoc]
    apply le_trans _ h₆
    exact mul_le_mul_right ((mul_le_mul_right h₅ (ENNReal.ofReal c)).trans (h s)) _
  have : IsFiniteMeasure (ENNReal.ofReal d • (MA Z).toSphere) :=
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (MA Z).toSphere univ)⟩
  refine Measure.le_intro fun s hs _ => ?_
  rw [hs.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top (ENNReal.ofReal d • (MA Z).toSphere) s)]
  exact iSup_le fun t => iSup_le fun hts => iSup_le fun ht =>
    (hborel t ht).trans (measure_mono hts)

end Dar.Rolling
