module

public import Dar.TransverseMean
public import Dar.SectionCoincidence

@[expose] public section

/-!
# Section representations of the three curvature densities

At a fixed normal, the three operators either have null endpoint
forms or are represented by one convex family of sections. Degree
zero and facets can be treated separately.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Boundary
open Competitor

variable {n k r : ℕ} {w : ℝ}

/-- Representation of the curvature forms at one normal. -/
def OnChart (w : ℝ) (r : ℕ) (X Y D : CurvatureOp n k) : Prop :=
  (∀ v, ⟪X v,v⟫ = 0 ∧ ⟪Y v,v⟫ = 0 ∧ 0 ≤ ⟪D v,v⟫) ∨
  ∃ (j : ℕ) (B : Submodule ℝ (E n)) (S : Transverse.Sheet (E n) ℝ B (E j)),
    S.Midpoint ∧ S.Represents w r X Y D

theorem OnChart.mean {X Y D : CurvatureOp n k} (h : OnChart w r X Y D)
    (hw : w ∈ Ioo (0:ℝ) 1) (v : Blade n k) :
    GeometricMean.mean w (fun z => ⟪X z,z⟫) (fun z => ⟪Y z,z⟫) v ≤
      Perturbed.c w^r * ⟪D v,v⟫ := by
  rcases h with h | ⟨j,B,S,hm,hr⟩
  · exact Transverse.null_mean hw h v
  · exact S.mean hw hm hr v

def CommonCharts (n : ℕ) [NeZero n] (w : ℝ) : Prop :=
  ∀ {K L A B : ConvexBody (E n)} {s t : ℝ},
    (interior (K : Set (E n))).Nonempty → (interior (L : Set (E n))).Nonempty →
    0 < s → K = A+s • unitBall n → 0 < t → L = B+t • unitBall n →
    HasPart L K → HasPart K L →
    ∀ {η : Measure (U n)} [IsFiniteMeasure η],
      (joint K).map Prod.fst ≪ η → (joint L).map Prod.fst ≪ η →
      (joint (K+L)).map Prod.fst ≪ η →
      ∀ {k r : ℕ}, k+r+1 = n → 0 < r → 0 < k →
        ∀ {X Y D : U n → CurvatureOp n k},
          CurvatureDensity η K A k X → CurvatureDensity η L B k Y →
          CurvatureDensity η (K+L) (A+L) k D →
          ∀ᵐ u ∂η, Module.finrank ℝ (affineSpan ℝ (exposed (K+L) u)).direction ≠ n-1 →
            OnChart w r (X u) (Y u) (D u)

end Dar.Boundary
