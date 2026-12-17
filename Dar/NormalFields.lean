module

public import Dar.NormalForm

@[expose] public section

/-!
# Finite tests on the normal levels

Choose every smooth closed representative of a class. A form defined
in a neighborhood of the closed level gives a bounded field and hence
a finite test for the supremum of local infima.
-/

open TauCeti
open scoped Manifold
open MeasureTheory Set ConvexBody Filter Topology TopologicalSpace
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Dar.Boundary.RegularPair
open Competitor Perturbed Vanishing

variable {n k : ℕ} [NeZero n] {w ε b : ℝ} {K₀ L₀ A B : ConvexBody (E n)}
  {s t γ : ℝ} {o : E n} {P : RegularPair w ε K₀ L₀}

noncomputable section

variable [hdim : Fact (Module.finrank ℝ (E n) = n-1+1)]

theorem reps_exist {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {m : ℕ} [Fact (Module.finrank ℝ V = m+1)]
    (D : Opens (RadialSphere V)) (hk : 1 ≤ k)
    (φ : Module.Dual ℝ (singularGroup k D)) :
    {v | ∃ η : closedForms (𝓡 m) D k, periods (𝓡 m) D hk η = φ ∧ v = normalVector η}.Nonempty := by
  obtain ⟨η,hη⟩ := periods_surjective (𝓡 m) D hk φ
  exact ⟨_,η,hη,rfl⟩

def smoothFields (P : RegularPair w ε K₀ L₀) (o : E n) (γ : ℝ) (hk : 1 ≤ k) :
    P.Fields o γ k where
  reps φ := {v | ∃ η : closedForms (𝓡 (n-1)) (P.normalDomain o γ) k,
    periods (𝓡 (n-1)) (P.normalDomain o γ) hk η = φ ∧ v = normalVector η}
  exists_rep := reps_exist (m := n-1) (P.normalDomain o γ) hk
  cont := by
    rintro _ _ ⟨η,_,rfl⟩
    exact normalVector_continuous η

theorem smoothFields_tests (hn : 2 ≤ n) (hs : 0 < s) (he : P.K = A+s • unitBall n)
    (B : ConvexBody (E n)) (o : E n) (γ : ℝ) (hk : 1 ≤ k) :
    (singular _).TestsNear k (P.level o γ) ((P.smoothFields o γ hk).costs A B).energies := by
  apply testsNear_of_closedForms (𝓡 (n-1)) (A := P.normalDomain o γ) hk
  intro D hD η
  let i : P.normalDomain o γ ≤ D := subset_closure.trans hD
  let ξ := closedForms.mpullback (Opens.inclusion i) (contMDiff_inclusion i) k η
  have hb := (isClosed_closure (s := P.level o γ)).isCompact
  obtain ⟨R,hR⟩ := hb.exists_bound_of_continuousOn ((normalVector_continuous η).mono hD)
  apply (P.smoothFields o γ hk).finite_of_bounded hn hs he B
    (ω := normalVector ξ) (R := R) ⟨ξ,rfl,rfl⟩
  intro u hu
  rw [show normalVector ξ u = normalVector η u from normalVector_restrict i η hu]
  exact hR u (subset_closure hu)

def smoothCosts (P : RegularPair w ε K₀ L₀) (A B : ConvexBody (E n))
    (o : E n) (γ : ℝ) (hk : 1 ≤ k) :=
  (P.smoothFields o γ hk).costs A B

end

end Dar.Boundary.RegularPair
