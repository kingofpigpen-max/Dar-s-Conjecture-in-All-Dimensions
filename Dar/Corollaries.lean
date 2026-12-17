module

public import Dar.Conjecture
public import Dar.Alternative

@[expose] public section

/-!
# The induction step and the dual inequality

The proof of the step compares consecutive infima directly. The
measure inequality follows from the equivalence in Theorem 1.13.
-/

namespace Dar

/-- Theorem 1.3 for every admissible weight. -/
theorem induction_step {j : ℕ} {w : ℝ} (hw : 1/2 < w) (hw' : w < 1) (hj : 2 ≤ j) :
    (model.data w).D (j+1) = (model.data w).D j :=
  local_energy_comparison.step hw hw' hj

/-- The product inequality for any three finite balanced measures. -/
theorem dual_product {n : ℕ} (hn : 1 ≤ n) : Dual.ProductEstimate n :=
  Dual.of_bound hn (dar hn)

end Dar
