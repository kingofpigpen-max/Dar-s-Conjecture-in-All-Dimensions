module

public import Dar.SmoothAction

@[expose] public section

/-!
# Local comparison on a common open set of normals

The energies are measured on compact subsets of the strict level.
The representatives on both sides are smooth forms on the same open
set, which may extend beyond that level.
-/

open Set ConvexBody TopologicalSpace Module
open scoped RealInnerProductSpace Pointwise ENNReal Manifold
namespace Dar.Boundary.Smoothing
open Competitor Vanishing TauCeti

variable {n k : ℕ} [NeZero n]

noncomputable def gap (H Z : ConvexBody (E n)) (u : U n) :=
  Z.innerSupportFun u.val - H.innerSupportFun u.val

noncomputable def minimum [Fact (finrank ℝ (E n) = n-1+1)] (K Y : ConvexBody (E n))
    (f : U n → ℝ) (S : Set (U n)) {A : Opens (U n)} (hk : 1 ≤ k)
    (φ : Module.Dual ℝ (singularGroup k A)) : ℝ≥0∞ :=
  ⨅ ξ : {ξ : closedForms (𝓡 (n-1)) A k // periods (𝓡 (n-1)) A hk ξ = φ},
    ENNReal.ofReal (action K Y (fun u => (f u)^(k+1)) S (normalVector ξ.val))

def LocalComparison [Fact (finrank ℝ (E n) = n-1+1)] (H Z Y X : ConvexBody (E n)) : Prop :=
  ∀ {A : Opens (U n)}, (∀ u, 0 < gap H Z u → u ∈ A) →
    ∀ {k : ℕ} (hk : 1 ≤ k), k ≤ n-3 → ∀ φ : Module.Dual ℝ (singularGroup k A),
    ∀ {S : Set (U n)}, IsCompact S → (∀ u ∈ S, 0 < gap H Z u) →
    ∀ δ : ℝ, 0 < δ → ∃ T : Set (U n), IsCompact T ∧ S ⊆ T ∧
      (∀ u ∈ T, 0 < gap H Z u) ∧ ∀ η : closedForms (𝓡 (n-1)) A k,
      periods (𝓡 (n-1)) A hk η = φ →
      minimum Z X (gap H Z) S hk φ ≤ ENNReal.ofReal (1+δ) *
        ENNReal.ofReal (action H Y (fun u => (gap H Z u)^(k+1)) T (normalVector η))

end Dar.Boundary.Smoothing
