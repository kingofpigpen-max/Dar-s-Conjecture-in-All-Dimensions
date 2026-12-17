module

public import Dar.BoundaryVariation

@[expose] public section

/-!
# Measures coupling contact and sum points to the summands

All five spaces of points can be embedded in the same compact space
of pairs of a normal and a position. We keep separate measures for
the two contact terms and the regularized sum.
-/

open MeasureTheory
open scoped RealInnerProductSpace

namespace Dar.Coupling
open Competitor Boundary

variable {n : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X]

/-- A component of the coupling has the prescribed source measure
and transports each normal to itself. -/
structure Component (φ : X → U n × E n) (Λ₀ : Measure X) (π : Measure (X × X)) : Prop where
  fst : π.map Prod.fst = Λ₀
  normals : ∀ᵐ z ∂π, (φ z.2).1 = (φ z.1).1

/-- The four components of the boundary decomposition. In the sum
component only the sum of the conditional means is prescribed. -/
structure Plan (φ : X → U n × E n) (ΛK ΛL ΛD τK τL : Measure X)
    (πK πL πDK πDL : Measure (X × X)) : Prop where
  left : Component φ ΛK πK
  right : Component φ ΛL πL
  sumLeft : Component φ ΛD πDK
  sumRight : Component φ ΛD πDL
  boundLeft : πK.map Prod.snd + πDK.map Prod.snd ≤ τK
  boundRight : πL.map Prod.snd + πDL.map Prod.snd ≤ τL
  meanLeft : ∀ g : C(X,ℝ), (∫ z, g z.1 • (φ z.2).2 ∂πK) = ∫ x, g x • (φ x).2 ∂ΛK
  meanRight : ∀ g : C(X,ℝ), (∫ z, g z.1 • (φ z.2).2 ∂πL) = ∫ x, g x • (φ x).2 ∂ΛL
  meanSum : ∀ g : C(X,ℝ), (∫ z, g z.1 • (φ z.2).2 ∂πDK) +
    (∫ z, g z.1 • (φ z.2).2 ∂πDL) = ∫ x, g x • (φ x).2 ∂ΛD

/-- The boundary inequality for all compatible triples, with all
numerical factors absorbed in the five measures. -/
def Inequality (φ : X → U n × E n) (ΛK ΛL ΛD τK τL : Measure X) : Prop :=
  ∀ F G H : U n × E n → ℝ, Boundary.Test F → Boundary.Test G → Boundary.Test H →
    (∀ (u : U n) (x y : E n), H (u,x+y) ≤ F (u,x) + G (u,y)) →
    (∫ x, F (φ x) ∂ΛK) + (∫ x, G (φ x) ∂ΛL) + (∫ x, H (φ x) ∂ΛD) ≤
      (∫ x, F (φ x) ∂τK) + (∫ x, G (φ x) ∂τL)

end Dar.Coupling
