module

public import Dar.Descent

@[expose] public section

/-!
# An induction criterion in terms of local energies

The comparison for curvature measures is available in every dimension.
Only the local estimate on representatives of a period class remains.
-/

open ConvexBody
open scoped Pointwise

namespace Dar
open Boundary Competitor Perturbed

theorem Remaining.of_forms
    (hf : ∀ {n : ℕ} [NeZero n] {w ε : ℝ} {K₀ L₀ A B : ConvexBody (E n)} {s t : ℝ}
      (P : RegularPair w ε K₀ L₀), 4 ≤ n → 1/2 < w → w < 1 → 0 < ε →
      0 < s → P.K = A+s • unitBall n → 0 < t → P.L = B+t • unitBall n →
      P.LocalMonotonicity A B) : Remaining where
  forms := hf

end Dar
