module

public import Dar.GibbsSmoothReps
public import Dar.RayIntegral

@[expose] public section

/-!
# A bounded measurable model for the weak pullback
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Metric exteriorPower
open scoped ContDiff RealInnerProductSpace Pointwise NNReal Manifold Topology

namespace Dar.Boundary.Smoothing
open Competitor Vanishing Gibbs

noncomputable section

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {x : E n}
  {r s t : ℝ} {Γ v : E n → E n} {M : ℝ≥0}
variable {J : Set (U n)} {A D : Opens (U n)} {W : Set (E n)}

variable [Fact (finrank ℝ (E n) = n-1+1)]

omit [NeZero n] in
theorem weak_model (hW : IsCompact W) (hΓ : LipschitzWith M Γ)
    (hU : MapsTo Γ W (radialCone A)) (a : A) (η : closedForms (𝓡 (n-1)) A k) :
    ∃ α : E n → Gibbs.Form n k, Measurable α ∧ (∃ C : ℝ, ∀ x, ‖α x‖ ≤ C) ∧
      EqOn α (weakPull Γ (pull a η)) W ∧ EqOn α 0 Wᶜ := by
  let β := pull a η ∘ Γ
  have hb : ContinuousOn β W := fun x hx =>
    ((pull_smooth_cone a η (hU hx)).continuousAt.comp hΓ.continuous.continuousAt).continuousWithinAt
  obtain ⟨C,hC⟩ := hW.exists_bound_of_continuousOn hb
  let f := W.indicator β
  have hm : Measurable f := (Over.indicator_measurable hW.measurableSet
    (continuousOn_iff_continuous_domRestrict.mp hb).stronglyMeasurable).measurable
  have hc : Continuous (fun p : Gibbs.Form n k × (E n →L[ℝ] E n) =>
      p.1.compContinuousLinearMap p.2) :=
    continuous_iff_continuousAt.mpr fun p =>
      (ContinuousAlternatingMap.hasStrictFDerivAt_compContinuousLinearMap p).continuousAt
  refine ⟨fun x => (f x).compContinuousLinearMap (fderiv ℝ Γ x),
    hc.measurable.comp (hm.prodMk (measurable_fderiv ℝ Γ)),⟨max C 0 * M^k,?_⟩,?_,?_⟩
  · intro x
    have hv : ‖f x‖ ≤ max C 0 := by
      by_cases hx : x ∈ W
      · rw [show f x = β x from indicator_of_mem hx β]
        exact (hC x hx).trans (le_max_left _ _)
      rw [show f x = 0 from indicator_of_notMem hx β,norm_zero]
      exact le_max_right _ _
    have h := (f x).norm_compContinuousLinearMap_le (fderiv ℝ Γ x)
    rw [Fintype.card_fin] at h
    exact h.trans (mul_le_mul hv (pow_le_pow_left₀ (norm_nonneg _)
      (norm_fderiv_le_of_lipschitz ℝ hΓ) k) (by positivity) (le_max_right _ _))
  · intro x hx
    dsimp only
    rw [show f x = β x from indicator_of_mem hx β]
    rfl
  · intro x hx
    dsimp only
    rw [show f x = 0 from indicator_of_notMem hx β]
    rfl

end
end Dar.Boundary.Smoothing
