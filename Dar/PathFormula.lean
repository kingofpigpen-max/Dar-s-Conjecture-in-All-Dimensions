module

public import Dar.PathOuter

@[expose] public section

/-!
# The weak homotopy formula

A Lipschitz extension on a compact neighborhood of the support
preserves all values and first derivatives used by the formula.
-/

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff NNReal

namespace Dar.Gibbs

open Competitor

namespace Path

variable {n k : ℕ} {Γ Q q : E n → E n} {J : Set (E n)}

theorem identity_congr {β : Field n k} {φ : E n → ℝ} {e : Fin (k+1) → E n}
    (hJ : IsCompact J) (he : ∀ y ∈ J, Q =ᶠ[𝓝 y] q)
    (h : Identity Γ q β φ e J) : Identity Γ Q β φ e J := by
  have hs (s : ℝ) (y) (hy : y ∈ J) : sample Γ Q (s,y) = sample Γ q (s,y) := by
    simp only [sample,linearPath,(he y hy).self_of_nhds,(he y hy).fderiv_eq]
  have hb : boundary Γ Q β φ e J = boundary Γ q β φ e J := by
    apply setIntegral_congr_fun hJ.measurableSet
    intro y hy
    simp only [hs 0 y hy,hs 1 y hy]
  have ht : bulk Γ Q β φ e J = bulk Γ q β φ e J := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro s _
    apply setIntegral_congr_fun hJ.measurableSet
    intro y hy
    simp only [hs s y hy]
  exact hb.trans (h.trans (congrArg Neg.neg ht.symm))

theorem lipschitz_extension (hJ : IsCompact J) (hQ : LocallyLipschitz Q) :
    ∃ (q : E n → E n) (M : ℝ≥0), LipschitzWith M q ∧ ∀ y ∈ J, Q =ᶠ[𝓝 y] q := by
  obtain ⟨B,hB,h,-⟩ := exists_compact_between hJ isOpen_univ (subset_univ J)
  obtain ⟨M,hM⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hB hQ.locallyLipschitzOn
  obtain ⟨q,hq,he⟩ := hM.extend_finite_dimension
  refine ⟨q,_,hq,fun y hy => ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp (h hy)] with x hx using he hx

end Path

open Dar.Gibbs.Path

theorem weak_homotopy (n k : ℕ) : WeakHomotopy n k := by
  intro J U hJ hU Γ Q K hΓ hQ hpath h₀ h₁ hₜ β hβ hc φ hφ hs e
  obtain ⟨q,M,hq,he⟩ := lipschitz_extension hJ hQ
  have hp (s : ℝ) (y) (hy : y ∈ J) : linearPath q s y = linearPath Q s y := by
    rw [linearPath,linearPath,(he y hy).self_of_nhds]
  have h : Identity Γ Q β φ e J := by
    refine identity_congr hJ he (outer_identity hJ hU ?_ β hβ hc φ hφ hs e hΓ hq h₀ ?_ ?_)
    · intro s h y hy
      rw [hp s y hy]
      exact hpath s h y hy
    · filter_upwards [ae_restrict_mem hJ.measurableSet,h₁] with y hy h
      rwa [← (he y hy).self_of_nhds]
    · filter_upwards [hₜ] with s h
      filter_upwards [ae_restrict_mem hJ.measurableSet,h] with y hy hd
      rwa [hp s y hy]
  simpa only [Identity,boundary,bulk,ends_sample,flux_sample] using h

end Dar.Gibbs
