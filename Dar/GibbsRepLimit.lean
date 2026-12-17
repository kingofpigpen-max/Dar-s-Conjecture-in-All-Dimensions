module

public import Dar.GibbsSmoothReps
public import Dar.FieldPairLimit

@[expose] public section

/-!
# Energy and mixed integrals of the smooth representatives
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Metric exteriorPower
open scoped ContDiff RealInnerProductSpace Pointwise NNReal Manifold Topology

namespace Dar.Boundary.Smoothing
open Competitor Vanishing Gibbs

noncomputable section

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {x : E n}
  {r s t : ℝ} {Γ v : E n → E n} {M : ℝ≥0}
variable {J : Set (U n)} {A D : Opens (U n)} {W : Set (E n)}

namespace Neighborhood

variable (N : Neighborhood K v A D J)

variable [Fact (finrank ℝ (E n) = n-1+1)]

theorem rep_limit (hn : 2 ≤ n) (hi : (0:E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n)
    (hJ : IsCompact J) (hJA : J ⊆ A) (a : A) (η : closedForms (𝓡 (n-1)) A k)
    (hk : 1 ≤ k) {h : ℝ} (hh : h ∈ Ioc 0 N.h₀) {α : E n → Gibbs.Form n k}
    (ha : EqOn α (Gibbs.weakPull N.Γ (pull a η)) N.W)
    {q : U n → ℝ} (hq : Continuous q) (h₀ : EqOn q 0 Jᶜ)
    (ξ : closedForms (𝓡 (n-1)) A k) :
    let b := average (potential K) h α
    ∃ e : ℕ → closedForms (𝓡 (n-1)) A k,
      (∀ i, periods (𝓡 (n-1)) A hk (e i) = periods (𝓡 (n-1)) A hk η) ∧
      Tendsto (fun i => action K Y q univ (normalVector (e i))) atTop
        (𝓝 (action K Y q univ b)) ∧
      Tendsto (fun i => ∫ z, mixed Y q (e i) ξ z ∂joint K) atTop
        (𝓝 (∫ z, q z.1 * ⟪curvature Y k z.2 (b z.1),normalVector ξ z.1⟫ ∂joint K)) := by
  obtain ⟨e,h₁,⟨C,hC⟩,h₂⟩ := N.smooth_reps (gauge_potential hi hs he) hJ hJA a η hk hh ha
  subst K
  exact ⟨e,h₁,pair_fixed hJ hJA hq h₀ hn hs ⟨0,hi⟩ hC h₂ ξ⟩

end Neighborhood

end
end Dar.Boundary.Smoothing
