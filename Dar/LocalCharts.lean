module

public import Dar.SectionJoint
public import Dar.SiteCover
public import Dar.ChartScale
public import Dar.SectionFamily
public import Dar.CommonCharts

@[expose] public section

/-!
# Local comparison for three members of a segment

The reference measure need only dominate the area measure of
the sum of the two generators. Each of the three sections may be
specified with its own parallel core.
-/

open Set MeasureTheory ConvexBody
open scoped Pointwise

namespace Dar.Boundary.Chart
open Competitor
set_option synthInstance.maxHeartbeats 150000

def LocalCharts (n : ℕ) [NeZero n] (w : ℝ) : Prop :=
  ∀ {j : ℕ} [NeZero j], 2 ≤ n → 2 ≤ j → w ∈ Ioo (0:ℝ) 1 →
  ∀ {F : Frame n j} {K L Y Z : ConvexBody (E n)} {s t x y δ : ℝ} {A : Set (U n)},
    Site F K L A δ → (∀ u ∈ A, (interior (F.foot (K+L) u)).Nonempty) →
    0 < s → K = Y+s • unitBall n → 0 < t → L = Z+t • unitBall n →
    0 < x → x < y → y < 1 →
    ∀ {η : Measure (U n)} [IsFiniteMeasure η], (joint (K+L)).map Prod.fst ≪ η →
    ∀ {k r : ℕ}, k+r+1 = n → 0 < r → 0 < k →
    ∀ {I J H : ConvexBody (E n)} {p q d : ℝ} {X V D : U n → CurvatureOp n k},
    0 < p → blend K L x = I+p • unitBall n →
    0 < q → blend K L y = J+q • unitBall n →
    0 < d → blend K L ((1-w)*x+w*y) = H+d • unitBall n →
    CurvatureDensity η (blend K L x) I k X →
    CurvatureDensity η (blend K L y) J k V →
    CurvatureDensity η (blend K L ((1-w)*x+w*y)) H k D →
    ∀ᵐ u ∂η, u ∈ A → OnChart w r ((1-w)^r • X u) (w^r • V u) (D u)

end Dar.Boundary.Chart
