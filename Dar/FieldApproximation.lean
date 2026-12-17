module

public import Dar.FieldTransfer

@[expose] public section

/-!
# Regularizations in the uniform closure of the prescribed class
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Topology
open scoped RealInnerProductSpace Pointwise Manifold
namespace Dar.Boundary.Smoothing
open Competitor Vanishing

variable {n k : ℕ} [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]
  {A : Opens (U n)} {J : Set (U n)} {q : U n → ℝ}

def ApproxRegularizes (_a : Weight A J q) (X : ℕ → ConvexBody (E n)) (t : ℕ → ℝ)
    (hk : 1 ≤ k) (η : ℕ → closedForms (𝓡 (n-1)) A k) : Prop :=
  ∃ C : ℝ, ∀ ξ : closedForms (𝓡 (n-1)) A k, ∀ ε : ℝ, 0 < ε →
    ∃ (ψ : ℕ → ℕ) (w : ℕ → U n → Blade n k) (v : C(U n,Blade n k)),
      StrictMono ψ ∧ TendstoUniformlyOn w v atTop J ∧
      ∀ᶠ i in atTop,
        (∀ δ : ℝ, 0 < δ → ∃ θ : closedForms (𝓡 (n-1)) A k,
          periods (𝓡 (n-1)) A hk θ = periods (𝓡 (n-1)) A hk (η (ψ i)) ∧
          ∀ u ∈ J, ‖normalVector θ u - w i u‖ ≤ δ) ∧
        action (X (ψ i)+t (ψ i) • unitBall n) (X (ψ i)) q univ (w i) ≤ C ∧
        (∫ z, q z.1 * ⟪curvature (X (ψ i)) k z.2 (w i z.1),normalVector ξ z.1⟫
          ∂joint (X (ψ i)+t (ψ i) • unitBall n)) ≤
          (∫ z, mixed (X (ψ i)) q (η (ψ i)) ξ z ∂joint (X (ψ i)+t (ψ i) • unitBall n)) + ε

end Dar.Boundary.Smoothing
