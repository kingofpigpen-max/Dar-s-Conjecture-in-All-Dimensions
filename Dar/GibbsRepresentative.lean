module

public import Dar.GibbsPerturb

@[expose] public section

/-!
# Replacing the average by a representative with the same periods
-/

open Set Filter Metric Topology MeasureTheory Module TauCeti TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Manifold

namespace Dar.Gibbs
open Competitor Vanishing

noncomputable section

variable {n k : ℕ} [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]
  {A : Opens (U n)} {F : E n → ℝ} {h : ℝ} {Γ : E n → E n} {M : ℝ≥0}
  {S : Set (ℝ × E n)} {J : Set (U n)} {W : Set (E n)}
  {γ : ℕ → E n → E n}

namespace Potential

variable (H : Potential F) (hh : 0 < h)
include H hh

theorem smooth_average (a : A) (η : closedForms (𝓡 (n-1)) A k) (hk : 1 ≤ k)
    (hS : IsCompact S) (hμ : ∀ᵐ p ∂noiseMeasure n, p ∈ S) (hJ : IsCompact J) (hJA : J ⊆ A)
    (hΓ : ContDiff ℝ ∞ Γ)
    (hc : ∀ p ∈ S, ∀ u ∈ J, ∀ t ∈ Icc (0:ℝ) 1,
      (1-t) • u.val+t • Γ (radiusMap F h p u.val) ∈ radialCone A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : closedForms (𝓡 (n-1)) A k, periods (𝓡 (n-1)) A hk φ = periods (𝓡 (n-1)) A hk η ∧
      ∀ u ∈ J, ‖normalVector φ u - ∫ p, perturb F h Γ a η p u ∂noiseMeasure n‖ ≤ ε := by
  let ψ := fun p => Γ ∘ radiusMap F h p
  have hv (p) (u) : perturb F h Γ a η p u = rayVector a η (ψ p) u :=
    H.candidate_ray hh a η p u (hΓ.differentiable (by simp) _)
  simp only [hv]
  apply ray_average a η hk hJ hJA hS hμ _ hc _ _ hε
  · exact fun p _ u => (hΓ.comp (H.radiusMap_smooth hh p)).contDiffAt
  · exact hΓ.continuous.comp ((H.radiusMap_continuous hh).comp
      (f:=fun p : S × J => (p.1.val,p.2.val)) (by fun_prop))
  · have he (p : ℝ × E n) (u : U n) :
        fderiv ℝ (ψ p ∘ NormedSpace.normalize) u.val =
          (fderiv ℝ Γ (radiusMap F h p u.val)).comp (radiusD F h p u) := by
      have hd := ((H.radiusMap_smooth hh p).differentiable (by simp) _).comp _
        ((smooth_normalize u).differentiableAt (by simp))
      rw [show ψ p ∘ NormedSpace.normalize = Γ ∘ (radiusMap F h p ∘ NormedSpace.normalize)
        from rfl,fderiv_comp _ (hΓ.differentiable (by simp) _) hd,
        Function.comp_apply,normalize_at_unit,radiusD]
    simp only [he]
    have h₁ := (H.radiusMap_continuous hh).comp
      (f:=fun p : S × J => (p.1.val,p.2.val)) (by fun_prop)
    have h₂ := (H.radiusMap_fderiv hh).comp
      (f:=fun p : S × J => (p.1.val,p.2.val)) (by fun_prop)
    exact ((hΓ.continuous_fderiv (by simp)).comp h₁).clm_comp h₂

end Potential

end
end Dar.Gibbs
