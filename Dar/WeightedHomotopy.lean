module

public import Dar.WeightedConvergence

@[expose] public section

/-!
# Weak homotopy with the differential of a Lipschitz scalar

The extra covector is evaluated at the base point throughout.
-/

open Set MeasureTheory
open scoped ContDiff NNReal

namespace Dar.Gibbs
open Competitor

theorem weighted_homotopy (n k : ℕ)
    {J U : Set (E n)} (hJ : IsCompact J) (hU : IsOpen U)
    {Γ Q : E n → E n} {K : ℝ≥0} (hΓ : LipschitzWith K Γ) (hQ : LocallyLipschitz Q)
    (hpath : ∀ s ∈ Icc (0:ℝ) 1, ∀ y ∈ J, Γ (linearPath Q s y) ∈ U)
    (h₀ : ∀ᵐ y ∂volume.restrict J, DifferentiableAt ℝ Γ y)
    (h₁ : ∀ᵐ y ∂volume.restrict J, DifferentiableAt ℝ Γ (Q y))
    (hₜ : ∀ᵐ s ∂volume.restrict (Icc (0:ℝ) 1),
      ∀ᵐ y ∂volume.restrict J, DifferentiableAt ℝ Γ (linearPath Q s y))
    (β : E n → E n [⋀^Fin (k+1)]→L[ℝ] ℝ) (hβ : ContDiffOn ℝ ∞ β U)
    (hc : ∀ x ∈ U, extDeriv β x = 0)
    (φ : E n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ J)
    (ψ : E n → ℝ) {L : ℝ≥0} (hψ : LipschitzWith L ψ) (e : Fin (k+2) → E n) :
    (∫ y in J, φ y * ∑ i : Fin (k+2), (-1:ℝ)^i.val * fderiv ℝ ψ y (e i) *
      (weakPull Γ β (Q y) (fderiv ℝ Q y ∘ e ∘ i.succAbove) -
        weakPull Γ β y (e ∘ i.succAbove))) =
      ∫ s in Icc (0:ℝ) 1, ∫ y in J, ∑ i : Fin (k+2), (-1:ℝ)^i.val * fderiv ℝ φ y (e i) *
        ∑ j : Fin (k+1), (-1:ℝ)^j.val * fderiv ℝ ψ y ((e ∘ i.succAbove) j) *
          weakPull Γ β (linearPath Q s y)
            (Fin.cons (Q y-y) (linearPart Q s y ∘ e ∘ i.succAbove ∘ j.succAbove)) := by
  have h := Weighted.formula hJ hU hΓ hQ hpath h₀ h₁ hₜ hβ hc hφ hs hψ e
  simp only [Weighted.Formula,Weighted.lhs_eq,Weighted.rhs_eq] at h
  exact h

end Dar.Gibbs
