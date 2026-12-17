module

public import Dar.BoundaryVariation

@[expose] public section

/-!
# Feasible translations of the intersection

The two coordinates describe the positions of a copy of the original
intersection inside the respective summands. The boundary cost uses
the same lifted measures in every position.
-/

open MeasureTheory Set ConvexBody

namespace Dar.Boundary
open Competitor

variable {n : ℕ}

/-- Positions of a common translate of the intersection relative to
each of the two bodies. -/
def positions (K L C : ConvexBody (E n)) : Set (E n × E n) :=
  {p | ∀ x ∈ C, x + p.1 ∈ K ∧ x + p.2 ∈ L}

/-- Total boundary cost of two test functions in a given position. -/
noncomputable def cost (μ ν : Measure (U n × E n)) (F G : U n × E n → ℝ)
    (p : E n × E n) : ℝ :=
  (∫ z, F (z.1,z.2+p.1) ∂μ) + (∫ z, G (z.1,z.2+p.2) ∂ν)

end Dar.Boundary
