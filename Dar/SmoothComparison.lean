module

public import Dar.CostPeriod

@[expose] public section

/-!
# Reduction to a local comparison of explicit integrals

On the open level take all smooth closed representatives of the
prescribed periods. In each energy first minimize on a compact subset,
then take the supremum over compact subsets. Finite tests, compact
control of periods and the transfer from the first body to the second
are theorems for these choices.
-/

open MeasureTheory Set ConvexBody Filter Topology TopologicalSpace
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Dar.Boundary.RegularPair
open Competitor Perturbed Vanishing

variable {n k : ℕ} [NeZero n] {w ε b : ℝ} {K₀ L₀ A B : ConvexBody (E n)}
  {s t γ : ℝ} {o : E n} {P : RegularPair w ε K₀ L₀}

/-- The local form of the upper estimate. Given the compact subset
on the first body, one may enlarge it on the second body. -/
def LocalMonotonicity (P : RegularPair w ε K₀ L₀) (A B : ConvexBody (E n)) : Prop :=
  letI : Fact (Module.finrank ℝ (E n) = n-1+1) := ⟨by
    rw [finrank_euclideanSpace,Fintype.card_fin,Nat.sub_add_cancel (NeZero.pos n)]⟩
  ∀ o ∈ interior (P.C : Set (E n)), ∀ k, ∀ hk : 1 ≤ k, k ≤ n-3 →
    (∃ C : ℝ, P.ControlsLeft C A B k) → ∀ γ : ℝ, 0 < γ →
      (P.smoothCosts A B o γ hk).LocalBound (1+γ) (n-1-k)

theorem LocalMonotonicity.comparison (h : P.LocalMonotonicity A B) (hn : 4 ≤ n)
    (hw : 1/2 < w) (hw' : w < 1) (hε : 0 < ε) (hlower : SumLower n w)
    (hs : 0 < s) (he : P.K = A+s • unitBall n) (ht : 0 < t) (hf : P.L = B+t • unitBall n)
    (hb : 1 < b) (hd : ∀ k < n-1, P.Dominates b A B k) : P.Comparison b := by
  let : Fact (Module.finrank ℝ (E n) = n-1+1) := ⟨by
    rw [finrank_euclideanSpace,Fintype.card_fin,Nat.sub_add_cancel (NeZero.pos n)]⟩
  have hn' : 2 ≤ n := by omega
  obtain ⟨C,_,hC⟩ := P.curvature_control hn' hw hw' hε hlower hs he ht hf
  intro o ho k hk hkm γ hγ _
  have hlt : k < n-1 := by omega
  have hm := h o ho k hk hkm ⟨C,hC k hlt⟩ γ hγ
  have hp := smooth_period hn' hs he B o γ hk hlt.le
  exact ⟨_,(P.smoothFields o γ hk).estimates hn' hs he ht hf hb (hd k hlt) hγ hp hm,
    smoothFields_tests hn' hs he B o γ hk⟩

end Dar.Boundary.RegularPair
