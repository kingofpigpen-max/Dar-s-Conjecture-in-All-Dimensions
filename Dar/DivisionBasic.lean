module

public import Dar.Slabs
public import Dar.Attainment
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

/-!
# Division by parallel hyperplanes

In product coordinates the first coordinate is height. A closed strip
retains both faces, so its intersection with a convex body is compact.
-/

open MeasureTheory Set
open scoped Pointwise

namespace Dar.Division

variable {j : ℕ} {X Y : Set (ℝ × Space j)} {a b c : ℝ}

/-- The part of a body in a closed strip. -/
def W (X : Set (ℝ × Space j)) (a b : ℝ) := X ∩ Prod.fst ⁻¹' Icc a b

theorem compact_W (hx : IsCompact X) (a b : ℝ) : IsCompact (W X a b) :=
  hx.inter_right (isClosed_Icc.preimage continuous_fst)

theorem convex_W (cx : Convex ℝ X) (a b : ℝ) : Convex ℝ (W X a b) := by
  intro x hx y hy u v hu hv huv
  exact ⟨cx hx.1 hy.1 hu hv huv, (convex_Icc a b) hx.2 hy.2 hu hv huv⟩

end Dar.Division
