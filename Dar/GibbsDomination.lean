module

public import Dar.GibbsPerturb
public import Dar.NormalBounded

@[expose] public section

/-!
# Domination of the averaged pullback

Only the pointwise limit uses differentiability of the original map.
The approximating derivatives need only be uniformly bounded.
-/

open Set Filter Metric Topology MeasureTheory Module TauCeti TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Manifold

namespace Dar.Gibbs
open Competitor Vanishing exteriorPower

noncomputable section

variable {n k : ℕ} [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]
  {A : Opens (U n)} {F : E n → ℝ} {h : ℝ} {Γ : E n → E n} {M : ℝ≥0}
  {S : Set (ℝ × E n)} {J : Set (U n)} {W : Set (E n)}
  {γ : ℕ → E n → E n}

namespace Potential

variable (H : Potential F) (hh : 0 < h)
include H hh

theorem perturb_bound (a : A) (η : closedForms (𝓡 (n-1)) A k)
    (hS : IsCompact S) (hJ : IsCompact J)
    {L : Set (E n)} (hL : IsCompact L) (hU : L ⊆ radialCone A) (M : ℝ≥0) :
    ∃ C : ℝ, ∀ (ψ : E n → E n), LipschitzWith M ψ →
      ∀ p ∈ S, ∀ u ∈ J, ψ (radiusMap F h p u.val) ∈ L →
        ‖perturb F h ψ a η p u‖ ≤ C := by
  have hc : ContinuousOn (pull a η) L :=
    fun _ hx => (pull_smooth_cone a η (hU hx)).continuousAt.continuousWithinAt
  obtain ⟨R,hR⟩ := hL.exists_bound_of_continuousOn hc
  obtain ⟨B,hB⟩ := (hS.prod hJ).exists_bound_of_continuousOn
    (H.radiusMap_fderiv hh).continuousOn
  let U₀ := (alternatingFormEquiv (E n) k).symm.toLinearMap.toContinuousLinearMap
  refine ⟨‖U₀‖ * (R * (M * B)^k),?_⟩
  intro ψ hψ p hp u hu hv
  rw [perturb_apply]
  apply (pullVector_bound _ _).trans
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg U₀)
  have h₁ := hR _ hv
  refine mul_le_mul h₁ (pow_le_pow_left₀ (norm_nonneg _) ?_ k)
    (by positivity) ((norm_nonneg _).trans h₁)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hψ) (hB (p,u) ⟨hp,hu⟩)
      (norm_nonneg _) (by positivity))

set_option maxHeartbeats 800000 in
theorem perturb_integral (a : A) (η : closedForms (𝓡 (n-1)) A k)
    (hS : IsCompact S) (hμ : ∀ᵐ p ∂noiseMeasure n, p ∈ S)
    (hΓ : LipschitzWith M Γ)
    (hs : ∀ i, ContDiff ℝ ∞ (γ i))
    (hv : TendstoUniformly γ Γ atTop)
    (hd : ∀ x, DifferentiableAt ℝ Γ x →
      Tendsto (fun i => fderiv ℝ (γ i) x) atTop (𝓝 (fderiv ℝ Γ x)))
    (hc : ∀ i, ∀ p ∈ S, ∀ u ∈ J, γ i (radiusMap F h p u.val) ∈ radialCone A)
    (hb : ∀ p ∈ S, ∀ u ∈ J, Γ (radiusMap F h p u.val) ∈ radialCone A)
    {C : ℝ} (hC : ∀ i, ∀ p ∈ S, ∀ u ∈ J, ‖perturb F h (γ i) a η p u‖ ≤ C)
    {u : U n} (hu : u ∈ J) :
    Tendsto (fun i => ∫ p, perturb F h (γ i) a η p u ∂noiseMeasure n) atTop
      (𝓝 (∫ p, perturb F h Γ a η p u ∂noiseMeasure n)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · refine Eventually.of_forall fun i => ?_
    have h : ContinuousOn (fun p => perturb F h (γ i) a η p u) S :=
      (H.perturb_continuous hh a η (hs i) (hc i)).comp
        (f:=fun p : ℝ × E n => (p,u)) (s:=S)
        (continuous_id.prodMk continuous_const).continuousOn (fun _ hp => ⟨hp,hu⟩)
    have hm := Over.indicator_measurable hS.measurableSet
      (continuousOn_iff_continuous_domRestrict.mp h).stronglyMeasurable
    exact hm.aestronglyMeasurable.congr (hμ.mono fun _ hp => indicator_of_mem hp _)
  · exact Eventually.of_forall fun i => hμ.mono fun p hp => hC i p hp u hu
  · exact integrable_const _
  · filter_upwards [hμ,H.ae_radius hh u (measurableSet_of_differentiableAt ℝ Γ)
      (hΓ.ae_differentiableAt (μ:=volume))] with p hp hdp
    exact perturb_limit a η p u (hb p hp u hu) (hv.tendsto_at _) (hd _ hdp)

end Potential

end
end Dar.Gibbs
