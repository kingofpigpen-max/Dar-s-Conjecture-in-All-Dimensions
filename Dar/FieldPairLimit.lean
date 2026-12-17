module

public import Dar.FieldApproximation

@[expose] public section

/-!
# Convergence of two fields on the same body

The representatives need only converge where the weight can be
nonzero. A bound on that compact set and integrability of the
curvature operator give domination.
-/

open Set Metric ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Topology
open scoped RealInnerProductSpace Pointwise Manifold

namespace Dar.Boundary.Smoothing
open Competitor Vanishing

noncomputable section

variable {n k : ℕ} [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]
  {A : Opens (U n)} {J : Set (U n)} {q : U n → ℝ}
  {s : ℝ} {Y : ConvexBody (E n)} {X : ℕ → ConvexBody (E n)} {t : ℕ → ℝ}
  {η ξ : ℕ → closedForms (𝓡 (n-1)) A k} {v w : U n → Blade n k}

set_option maxHeartbeats 800000 in
theorem mixed_fixed (hJ : IsCompact J) (hJA : J ⊆ A) (hq : Continuous q)
    (h₀ : EqOn q 0 Jᶜ)
    (hn : 2 ≤ n) (hs : 0 < s)
    (hi : (interior (↑(Y+s • unitBall n) : Set (E n))).Nonempty)
    {B C : ℝ} (hb : ∀ i, ∀ u ∈ J, ‖normalVector (η i) u‖ ≤ B)
    (hc : ∀ i, ∀ u ∈ J, ‖normalVector (ξ i) u‖ ≤ C)
    (hη : ∀ u ∈ J, Tendsto (fun i => normalVector (η i) u) atTop (𝓝 (v u)))
    (hξ : ∀ u ∈ J, Tendsto (fun i => normalVector (ξ i) u) atTop (𝓝 (w u))) :
    Tendsto (fun i => ∫ z, mixed Y q (η i) (ξ i) z ∂joint (Y+s • unitBall n)) atTop
      (𝓝 (∫ z, q z.1 * ⟪curvature Y k z.2 (v z.1),w z.1⟫ ∂joint (Y+s • unitBall n))) := by
  obtain ⟨R,hR⟩ := isCompact_univ.exists_bound_of_continuousOn hq.continuousOn
  let : IsFiniteMeasure (surf (Y+s • unitBall n)) := surf_finite hn hi
  let : IsFiniteMeasure (joint (Y+s • unitBall n)) := by unfold joint; infer_instance
  obtain ⟨D,hD⟩ := curvature_bound n k hs
  let P (z : U n × E n) := curvature Y k z.2
  apply tendsto_integral_filter_of_dominated_convergence
    (fun _ => |R| * (|D| * |B| * |C|))
  · exact Eventually.of_forall fun i =>
      (mixed_integrable hn hs rfl hi hq hJ hJA h₀ (η i) (ξ i)).aestronglyMeasurable
  · refine Eventually.of_forall fun i => ?_
    filter_upwards [joint_bundle hn hi] with z hz
    by_cases hu : z.1 ∈ J
    · rw [mixed,norm_mul]
      refine mul_le_mul ((hR _ (mem_univ _)).trans (le_abs_self _)) ?_ (norm_nonneg _)
        (abs_nonneg _)
      refine (norm_inner_le_norm _ _).trans ?_
      have h₁ := ((P z).le_opNorm_of_le ((hb i _ hu).trans (le_abs_self _))).trans
        (mul_le_mul_of_nonneg_right ((hD Y z hz).trans (le_abs_self _)) (abs_nonneg _))
      exact mul_le_mul h₁
        ((hc i _ hu).trans (le_abs_self _)) (norm_nonneg _) (by positivity)
    · rw [mixed,show q z.1 = 0 from h₀ hu,zero_mul,norm_zero]
      positivity
  · exact integrable_const _
  · refine Eventually.of_forall fun z => ?_
    by_cases hu : z.1 ∈ J
    · exact tendsto_const_nhds.mul ((((P z).continuous.tendsto _).comp
        (hη _ hu)).inner (hξ _ hu))
    · simp only [mixed,show q z.1 = 0 from h₀ hu,zero_mul]
      exact tendsto_const_nhds
theorem pair_fixed (hJ : IsCompact J) (hJA : J ⊆ A) (hq : Continuous q)
    (h₀ : EqOn q 0 Jᶜ)
    (hn : 2 ≤ n) (hs : 0 < s)
    (hi : (interior (↑(Y+s • unitBall n) : Set (E n))).Nonempty)
    {B : ℝ} (hb : ∀ i, ∀ u ∈ J, ‖normalVector (η i) u‖ ≤ B)
    (hη : ∀ u ∈ J, Tendsto (fun i => normalVector (η i) u) atTop (𝓝 (v u)))
    (ζ : closedForms (𝓡 (n-1)) A k) :
    Tendsto (fun i => action (Y+s • unitBall n) Y q univ (normalVector (η i))) atTop
      (𝓝 (action (Y+s • unitBall n) Y q univ v)) ∧
    Tendsto (fun i => ∫ z, mixed Y q (η i) ζ z ∂joint (Y+s • unitBall n)) atTop
      (𝓝 (∫ z, q z.1 * ⟪curvature Y k z.2 (v z.1),normalVector ζ z.1⟫ ∂joint (Y+s • unitBall n))) := by
  obtain ⟨C,hC⟩ := hJ.exists_bound_of_continuousOn ((normalVector_continuous ζ).mono hJA)
  constructor
  · simp only [action,preimage_univ,setIntegral_univ]
    exact mixed_fixed hJ hJA hq h₀ hn hs hi hb hb hη hη
  · exact mixed_fixed hJ hJA hq h₀ hn hs hi hb (ξ:=fun _ => ζ) (fun _ => hC)
      hη (w:=normalVector ζ) (fun _ _ => tendsto_const_nhds)

end
end Dar.Boundary.Smoothing
