module

public import Dar.ActionVariation

@[expose] public section

/-!
# An upper bound for the minimum over a period class

On the compact set of interest the weight agrees with the prescribed
power of the support gap. Outside a larger compact set it vanishes.
The estimate requires only one mixed test at a time.
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal Manifold
namespace Dar.Boundary.Smoothing
open Competitor Vanishing

variable {n k : ℕ} [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]
  {H Y : ConvexBody (E n)} {A : Opens (U n)} {s : ℝ}
  {T J : Set (U n)} {q f χ : U n → ℝ}

theorem mixed_self (H Y : ConvexBody (E n)) (q : U n → ℝ) (ψ : closedForms (𝓡 (n-1)) A k) :
    action H Y q univ (normalVector ψ) = ∫ z, mixed Y q ψ ψ z ∂joint H := by
  rw [action,preimage_univ,setIntegral_univ]; rfl

theorem minimum_of_mixed (hn : 2 ≤ n) (hs : 0 < s) (he : H = Y+s • unitBall n)
    (hi : (interior (H : Set (E n))).Nonempty)
    (hk : 1 ≤ k) (φ : Module.Dual ℝ (singularGroup k A))
    (hT : IsCompact T) (hq : Continuous q) (hp : ∀ u, 0 ≤ q u)
    (hJ : IsCompact J) (hJA : J ⊆ A) (h₀ : EqOn q 0 Jᶜ)
    (h₁ : ∀ u ∈ T, q u = (f u)^(k+1))
    {B C : ℝ} (hB : 0 ≤ B)
    (ht : ∀ ξ : closedForms (𝓡 (n-1)) A k, ∀ ε : ℝ, 0 < ε →
      ∃ η : closedForms (𝓡 (n-1)) A k, periods (𝓡 (n-1)) A hk η = φ ∧
        action H Y q univ (normalVector η) ≤ C ∧
        (∫ z, mixed Y q η ξ z ∂joint H) ≤
          Real.sqrt (B * action H Y q univ (normalVector ξ)) + ε) :
    minimum H Y f T hk φ ≤ ENNReal.ofReal B := by
  subst H
  let H := Y+s • unitBall n
  let p := periods (𝓡 (n-1)) A hk
  let X := {ξ : closedForms (𝓡 (n-1)) A k // p ξ = φ}
  let Q (x : X) := action H Y q univ (normalVector x.val)
  let R (y x : X) := ∫ z, mixed Y q y.val x.val z ∂joint H
  obtain ⟨ω,hω⟩ := periods_surjective (𝓡 (n-1)) A hk φ
  let : Nonempty X := ⟨⟨ω,hω⟩⟩
  have ha (ξ : closedForms (𝓡 (n-1)) A k) :
      ∀ᵐ z ∂joint H, 0 ≤ mixed Y q ξ ξ z := by
    filter_upwards [curvature_positive_ae_joint hn hs hi k] with z hz
    exact mul_nonneg (hp _) (hz.2 _)
  have hd : (⨅ x, Q x) ≤ B := by
    apply quadratic_infimum (R:=R) (C:=C) hB
    · intro x
      unfold Q
      rw [mixed_self]
      exact integral_nonneg_of_ae (ha _)
    · intro x y a _
      have hx : p ((1-a) • x.val + a • y.val) = φ := by
        rw [map_add,map_smul,map_smul,x.property,y.property,← add_smul,sub_add_cancel,one_smul]
      exact ⟨⟨_,hx⟩,(action_mix hn hs rfl hi hq hJ hJA h₀ x.val y.val a).le⟩
    · intro x ε hε
      obtain ⟨η,hη,hc,hr⟩ := ht x.val ε hε
      exact ⟨⟨η,hη⟩,hc,hr⟩
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hd)
  rw [ENNReal.ofReal_iInf]
  refine le_iInf fun x => (iInf_le _ x).trans (ENNReal.ofReal_le_ofReal ?_)
  change action H Y _ T (normalVector x.val) ≤ Q x
  unfold Q
  rw [mixed_self,action]
  have hm : MeasurableSet (Prod.fst ⁻¹' T : Set (U n × E n)) := measurable_fst hT.measurableSet
  refine le_trans (b:=∫ z in Prod.fst ⁻¹' T, mixed Y q x.val x.val z ∂joint H) ?_ ?_
  · apply le_of_eq
    apply setIntegral_congr_fun hm
    intro z hz
    simp only [mixed,h₁ z.1 hz]
  · exact setIntegral_le_integral
      (mixed_integrable hn hs rfl hi hq hJ hJA h₀ x.val x.val) (ha _)

end Dar.Boundary.Smoothing
