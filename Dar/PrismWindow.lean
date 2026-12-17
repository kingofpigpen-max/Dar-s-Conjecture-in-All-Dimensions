module

public import Dar.DivisionBasic
public import Dar.Bodies

@[expose] public section

/-!
# Window data in the line case

The first body lies between two parallel hyperplanes. Their slab cuts
out the whole intersection from the second body and is optimal among
all translates of the slab.
-/

open MeasureTheory Set
open scoped Pointwise

namespace Dar.Prism
open Division

variable {j : ℕ}

/-- Product coordinates with the direction of the two contact atoms
as the first coordinate, allowing an interchange of the summands. -/
structure Window (P : Bodies (j + 1)) where
  X : Set (ℝ × Space j)
  Y : Set (ℝ × Space j)
  l : ℝ
  r : ℝ
  lt : l < r
  hx : IsCompact X
  hy : IsCompact Y
  cx : Convex ℝ X
  cy : Convex ℝ Y
  ix : (0 : ℝ × Space j) ∈ interior X
  iy : (0 : ℝ × Space j) ∈ interior Y
  volumes : (volume.real X = volume.real P.K ∧ volume.real Y = volume.real P.L) ∨
    (volume.real X = volume.real P.L ∧ volume.real Y = volume.real P.K)
  sum : volume.real (X + Y) = P.volumes.sumVol
  heights : ∀ p ∈ X, p.1 ∈ Icc l r
  inter : X ∩ Y = W Y l r
  unit : volume.real (W Y l r) = 1
  bound : ∀ t : ℝ, volume.real (W Y t (t + (r - l))) ≤ 1

end Dar.Prism
