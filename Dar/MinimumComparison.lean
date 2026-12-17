module

public import Dar.ActionSimilarity
public import Dar.ActionCompact

@[expose] public section

/-!
# Comparison of local infima

Weights may be compared on the compact set of integration. A common
translation preserves the infimum, while a dilation contributes one
power for each surface dimension and removes one for each exterior
degree.
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal Manifold
namespace Dar.Boundary.Smoothing
open Competitor Vanishing

variable {n k : ℕ} [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]
  {H Y : ConvexBody (E n)} {A : Opens (U n)} {s : ℝ}
  {T J : Set (U n)} {q f χ : U n → ℝ}


theorem minimum_shift (hn : 2 ≤ n) (hi : (interior (H : Set (E n))).Nonempty)
    (hT : MeasurableSet T) (a : E n) (Y : ConvexBody (E n)) (f : U n → ℝ)
    (hk : 1 ≤ k) (φ : Module.Dual ℝ (singularGroup k A)) :
    minimum (a +ᵥ H) (a +ᵥ Y) f T hk φ = minimum H Y f T hk φ := by
  unfold minimum
  exact iInf_congr fun _ => congrArg _ (action_shift hn hi hT a Y _ _)

theorem minimum_dilate (hn : 2 ≤ n) (hi : (interior (H : Set (E n))).Nonempty)
    (hT : MeasurableSet T) (hs : 0 < s) (Y : ConvexBody (E n)) (f : U n → ℝ)
    (hk : 1 ≤ k) (hk' : k ≤ n-1) (φ : Module.Dual ℝ (singularGroup k A)) :
    minimum (s • H) (s • Y) f T hk φ = ENNReal.ofReal (s^(n-1-k)) * minimum H Y f T hk φ := by
  obtain ⟨η,hη⟩ := periods_surjective (𝓡 (n-1)) A hk φ
  let : Nonempty {ξ : closedForms (𝓡 (n-1)) A k // periods (𝓡 (n-1)) A hk ξ = φ} := ⟨⟨η,hη⟩⟩
  unfold minimum
  rw [ENNReal.mul_iInf (fun h => (ENNReal.ofReal_ne_top h).elim)]
  refine iInf_congr fun ξ => ?_
  rw [action_dilate hn hi hT hs Y _ _ hk',ENNReal.ofReal_mul (by positivity)]

theorem minimum_weight (hn : 2 ≤ n) (hs : 0 < s) (he : H = Y+s • unitBall n)
    (hi : (interior (H : Set (E n))).Nonempty) (hT : IsCompact T) (ht : T ⊆ A)
    (hf : Continuous f) (hq : Continuous q) {b : ℝ} (hb : 0 < b)
    (hp : ∀ u ∈ T, 0 ≤ f u) (hle : ∀ u ∈ T, f u ≤ b * q u) (hk : 1 ≤ k)
    (φ : Module.Dual ℝ (singularGroup k A)) :
    minimum H Y f T hk φ ≤ ENNReal.ofReal (b^(k+1)) * minimum H Y q T hk φ := by
  obtain ⟨η,hη⟩ := periods_surjective (𝓡 (n-1)) A hk φ
  let : Nonempty {ξ : closedForms (𝓡 (n-1)) A k // periods (𝓡 (n-1)) A hk ξ = φ} := ⟨⟨η,hη⟩⟩
  subst H
  unfold minimum
  rw [ENNReal.mul_iInf (fun h => (ENNReal.ofReal_ne_top h).elim)]
  refine iInf_mono fun ξ => ?_
  obtain ⟨v,hv,ev⟩ := extend_blade hT A.isOpen ht (normalVector_continuous ξ.val)
  rw [← ENNReal.ofReal_mul (by positivity),
    ← action_congr _ _ _ hT.measurableSet ev,← action_congr _ _ _ hT.measurableSet ev]
  apply ENNReal.ofReal_le_ofReal
  simp only [action]
  rw [← integral_const_mul]
  refine integral_mono_ae (action_integrable hn hs rfl hi (hf.pow (k+1)) hv).integrableOn
    ((action_integrable hn hs rfl hi (hq.pow (k+1)) hv).integrableOn.const_mul _) ?_
  have hm : MeasurableSet (Prod.fst ⁻¹' T : Set (U n × E n)) := measurable_fst hT.measurableSet
  filter_upwards [ae_mono Measure.restrict_le_self (curvature_positive_ae_joint hn hs hi k),
    ae_restrict_mem hm] with z hz hz'
  rw [← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hp z.1 hz') (hle _ hz') _) (hz.2 _)

theorem LocalComparison.infimum {Z X : ConvexBody (E n)} (h : LocalComparison H Z Y X)
    (hA : ∀ u, 0 < gap H Z u → u ∈ A) (hk : 1 ≤ k) (hk' : k ≤ n-3)
    (φ : Module.Dual ℝ (singularGroup k A)) (hT : IsCompact T)
    (hp : ∀ u ∈ T, 0 < gap H Z u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ J : Set (U n), IsCompact J ∧ (∀ u ∈ J, 0 < gap H Z u) ∧
      minimum Z X (gap H Z) T hk φ ≤
        ENNReal.ofReal (1+δ) * minimum H Y (gap H Z) J hk φ := by
  obtain ⟨J,hJ,_,hj,hbound⟩ := h hA hk hk' φ hT hp δ hδ
  obtain ⟨η,hη⟩ := periods_surjective (𝓡 (n-1)) A hk φ
  let : Nonempty {ξ : closedForms (𝓡 (n-1)) A k // periods (𝓡 (n-1)) A hk ξ = φ} := ⟨⟨η,hη⟩⟩
  refine ⟨J,hJ,hj,?_⟩
  unfold minimum
  rw [ENNReal.mul_iInf (fun e => (ENNReal.ofReal_ne_top e).elim)]
  exact le_iInf fun ξ => hbound ξ.val ξ.property

end Dar.Boundary.Smoothing
