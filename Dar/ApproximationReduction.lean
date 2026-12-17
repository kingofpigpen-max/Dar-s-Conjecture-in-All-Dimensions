module

public import Dar.IntersectionReduction
public import Dar.FormSmoothMinimum
public import Dar.SupportComparison

@[expose] public section

/-!
# Reduction to approximation on one parallel body

The smooth estimate applies to positive smooth support functions.
To pass to an arbitrary pair it remains to control the lower limit
on the first body and to approximate a transferred representative
on the second. Each assertion concerns a single body.
-/

open Set ConvexBody Module
open scoped Pointwise

namespace Dar
open Boundary Competitor

namespace Boundary.Smoothing

variable {n : ℕ} [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]

structure Limits (n : ℕ) [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)] : Prop where
  lower : ∀ {Z X : ConvexBody (E n)} {t : ℝ}, 0 < t → Z = X+t • unitBall n →
    (0 : E n) ∈ interior (Z : Set (E n)) → LowerStable Z X t
  upper : ∀ {C : ConvexBody (E n)} {r : ℝ},
    (0 : E n) ∈ interior (C : Set (E n)) → 0 < r →
    PullbackApproximation (C+r • unitBall n) C

theorem Limits.estimates (h : Limits n) (hn : 4 ≤ n) : Intersection.Estimates n := by
  refine ⟨?_,h.upper⟩
  obtain _ | _ | m := n
  · omega
  · omega
  let : NeZero m := ⟨by omega⟩
  let : Fact (finrank ℝ (E (m+1+1)) = m+1+1) :=
    ⟨by rw [finrank_euclideanSpace,Fintype.card_fin]⟩
  let o := (finBasisOfFinrankEq ℝ (E (m+1+1))
    (show finrank ℝ (E (m+1+1)) = m+1+1 from Fact.out)).orientation
  intro H Z B A r s hr he hs hf hi hj
  exact local_comparison (smoothEstimate o) hr he hs hf hi (h.lower hs hf hj)

end Boundary.Smoothing

theorem Remaining.of_limits
    (h : ∀ {n : ℕ} [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)],
      4 ≤ n → Smoothing.Limits n) : Remaining :=
  Remaining.of_approximation fun hn => (h hn).estimates hn

end Dar
