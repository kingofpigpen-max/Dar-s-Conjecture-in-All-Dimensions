module

public import Dar.LevelComparison

@[expose] public section

/-!
# The two levels of a selected configuration

The threshold for the geometric comparison is uniform for origins
in the horizontal unit ball inside the intersection. Only the two
limiting support functions are prescribed. The approximating sequences
may be chosen after the origin and the levels have been fixed.
-/

open Set Module
open scoped Pointwise

namespace Dar.Configuration
open Competitor Schwarz Vanishing

variable {j r : ℕ} {w : ℝ} (A : Configuration w j r)

/-- The conclusions of the geometric comparison at both levels. -/
theorem level_comparison_near (hA : A.Affine) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : A.S, ‖z‖ < 1 → z.val ∈ interior (A.C : Set (E (j+1))) →
    ∀ P : Supports (U (j+1)), P.K = h (-z.val +ᵥ A.K) → P.C = h (-z.val +ᵥ A.C) →
    ∀ {lo hi : ℝ} (hl : 0 < lo) (hg : lo < hi), hi < δ →
      (A.levels P hl hg).Comparison (j+1) r := by
  obtain ⟨a,ha,hconn⟩ := A.origin_connected
  obtain ⟨b,hb,hret⟩ := A.origin_retraction hA
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro z hnorm hz P hK hC lo hi hl hg hs
  have he (γ : ℝ) : P.level γ = level (-z.val +ᵥ A.K) (-z.val +ᵥ A.C) (1+γ) := by
    unfold Supports.level
    rw [hK,hC]
    rfl
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hs
  obtain ⟨hc,hc'⟩ := hconn z.val hz lo ⟨hl,hg.trans hs₁⟩
  apply A.level_comparison P hl hg
  · rwa [he]
  · rwa [he]
  · rw [he]
    exact A.origin_proper hz hl
  · rw [he,he]
    exact hret z hnorm hz lo hi hl hg hs₂

/-- Vanishing before imposing the close-level hypothesis. -/
theorem level_vanishing_near (hA : A.Affine) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : A.S, ‖z‖ < 1 → z.val ∈ interior (A.C : Set (E (j+1))) →
    ∀ P : Supports (U (j+1)), P.K = h (-z.val +ᵥ A.K) → P.C = h (-z.val +ᵥ A.C) →
    ∀ {lo hi : ℝ} (hl : 0 < lo) (hg : lo < hi), hi < δ →
      (A.levels P hl hg).Middle (j+1) →
      (P.level lo ∩ horizontal A.vertical).Nonempty ∧
      (∀ k, (A.levels P hl hg).wholeMap k = 0) ∧
      (∀ k, (A.levels P hl hg).restrictedMap k = 0) := by
  obtain ⟨δ,hδ,h⟩ := A.level_comparison_near hA
  refine ⟨δ,hδ,?_⟩
  intro z hnorm hz P hK hC lo hi hl hg hs hm
  have hc := h z hnorm hz P hK hC hl hg hs
  exact ⟨hc.nonempty hm,hc.whole_zero hm,hc.restricted_zero hm⟩

/-- All the homological inputs for the Euler calculation, conditional
only on the middle-degree estimates and close-level surjectivity. -/
theorem level_facts_near (hA : A.Affine) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : A.S, ‖z‖ < 1 → z.val ∈ interior (A.C : Set (E (j+1))) →
    ∀ P : Supports (U (j+1)), P.K = h (-z.val +ᵥ A.K) → P.C = h (-z.val +ᵥ A.C) →
    ∀ {lo hi : ℝ} (hl : 0 < lo) (hg : lo < hi), hi < δ →
      (4 ≤ j+1 → ∃ b, 1 < b ∧ hi < cutoff j b ∧
        Nonempty ((singular (U (j+1))).Regularization P (j+1) b)) →
      (∀ k, Function.Surjective ((A.levels P hl hg).restrictedMap k)) →
      (A.levels P hl hg).Facts (j+1) r := by
  obtain ⟨δ,hδ,h⟩ := A.level_comparison_near hA
  exact ⟨δ,hδ,fun z hnorm hz P hK hC _ _ hl hg hs =>
    (h z hnorm hz P hK hC hl hg hs).facts⟩

/-- The same conclusion with the original choice of origin. -/
theorem level_facts (hA : A.Affine) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P : Supports (U (j+1)), P.K = h A.K → P.C = h A.C →
    ∀ {lo hi : ℝ} (hl : 0 < lo) (hg : lo < hi), hi < δ →
      (4 ≤ j+1 → ∃ b, 1 < b ∧ hi < cutoff j b ∧
        Nonempty ((singular (U (j+1))).Regularization P (j+1) b)) →
      (∀ k, Function.Surjective ((A.levels P hl hg).restrictedMap k)) →
      (A.levels P hl hg).Facts (j+1) r := by
  obtain ⟨δ,hδ,h⟩ := A.level_facts_near hA
  refine ⟨δ,hδ,?_⟩
  simpa only [Submodule.coe_zero,neg_zero,zero_vadd] using
    h 0 (by simp) A.contacts.inside

end Dar.Configuration
