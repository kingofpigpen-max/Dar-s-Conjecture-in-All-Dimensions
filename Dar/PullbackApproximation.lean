module

public import Dar.LocalComparison

@[expose] public section

/-!
# Approximation of the pullback of a normal form

A Lipschitz map on the boundary determines a representative in the
same class as the normal map if the positive combinations of their
values remain in the cone over the original open set. The quadratic
test avoids inverting a possibly singular second fundamental form.
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti
open scoped RealInnerProductSpace Pointwise ENNReal Manifold
namespace Dar.Boundary.Smoothing
open Competitor Vanishing

variable {n : ℕ} [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]

def PullbackApproximation (H Y : ConvexBody (E n)) : Prop :=
  ∀ {A D : Opens (U n)}, D ≤ A →
    ∀ {k : ℕ} (hk : 1 ≤ k), k ≤ n-3 →
    ∀ {T : Set (U n)}, IsCompact T → T ⊆ D →
    ∀ {f : U n → ℝ}, Continuous f → (∀ u ∈ D, 0 < f u) →
    ∀ (η : closedForms (𝓡 (n-1)) A k)
      (v : E n → E n) (V : E n → U n), (∃ M, LipschitzWith M v) →
    (∀ z ∈ bundle H, z.1 ∈ D → (V z.2).val = v z.2 ∧
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a+b →
        ∃ u ∈ A, ∃ c : ℝ, 0 < c ∧ a • z.1.val + b • v z.2 = c • u.val) →
    ∀ g : U n × E n → ℝ,
    (∀ J : Set (U n), IsCompact J → J ⊆ D → IntegrableOn g (Prod.fst ⁻¹' J) (joint H)) →
    (∀ᵐ z ∂joint H, z.1 ∈ D → 0 ≤ g z ∧ DifferentiableAt ℝ v z.2 ∧
      ∀ ξ : Blade n k, (f z.1)^(k+1) *
        ⟪normalVector η (V z.2), exteriorPower.map k (fderiv ℝ v z.2).toLinearMap ξ⟫^2 ≤
          g z * ⟪curvature Y k z.2 ξ,ξ⟫) →
    minimum H Y f T hk (periods (𝓡 (n-1)) A hk η) ≤
      ENNReal.ofReal (∫ z in Prod.fst ⁻¹' T, g z ∂joint H)

end Dar.Boundary.Smoothing
