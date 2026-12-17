module

public import Dar.SmoothGauss
public import Dar.GibbsHomotopy
public import Dar.NormalRay

@[expose] public section

/-!
# A normal form on a radial annulus
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Metric exteriorPower
open scoped RealInnerProductSpace Pointwise NNReal Manifold Topology

namespace Dar.Boundary.Smoothing
open Competitor Vanishing

noncomputable section

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {x : E n}
  {r s t : ℝ} {Γ v : E n → E n} {M : ℝ≥0}

def rayDomain (K : ConvexBody (E n)) (a b : ℝ) (R : Set (U n)) :=
  {y : E n | a ≤ ‖y‖ ∧ ‖y‖ ≤ b ∧ rayGauss K y ∈ Subtype.val '' R}

variable [Fact (finrank ℝ (E n) = n-1+1)] {A : Opens (U n)}

def rayForm (K : ConvexBody (E n)) (a₀ : A) (η : closedForms (𝓡 (n-1)) A k) :=
  Gibbs.weakPull (rayGauss K) (pull a₀ η)

end
end Dar.Boundary.Smoothing
