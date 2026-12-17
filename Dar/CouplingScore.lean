module

public import Dar.CouplingData

@[expose] public section

/-!
# Tests for marginal, normal and position

The normal defect is nonnegative on pairs of unit vectors and vanishes
precisely when they agree. It suffices to prescribe its total integral.
The position term on the two sum components has a common coefficient.
-/

open MeasureTheory
open scoped RealInnerProductSpace

namespace Dar.Coupling
open Competitor

variable {n : ℕ} {X : Type} [MetricSpace X]

noncomputable def score (φ : X → U n × E n) (g : C(X,ℝ)) (d : ℝ) (b : C(X,E n))
    (z : X × X) : ℝ :=
  g z.1 + d * (1 - ⟪(φ z.1).1.val,(φ z.2).1.val⟫) + ⟪b z.1,(φ z.2).2⟫

variable [MeasurableSpace X]

def Single (φ : X → U n × E n) (Λ : Measure X) (π : Measure (X × X)) : Prop :=
  ∀ (g : C(X,ℝ)) (d : ℝ) (b : C(X,E n)),
    (∫ z, score φ g d b z ∂π) = ∫ i, g i + ⟪b i,(φ i).2⟫ ∂Λ

def Double (φ : X → U n × E n) (Λ : Measure X) (π η : Measure (X × X)) : Prop :=
  ∀ (g k : C(X,ℝ)) (d e : ℝ) (b : C(X,E n)),
    (∫ z, score φ g d b z ∂π) + (∫ z, score φ k e b z ∂η) =
      ∫ i, (g i + k i) + ⟪b i,(φ i).2⟫ ∂Λ

end Dar.Coupling
