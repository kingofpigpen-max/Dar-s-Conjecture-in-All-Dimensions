module

public import Dar.GibbsMaps
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic

@[expose] public section

/-!
# A weak homotopy formula for pullbacks of closed forms

The endpoints and the interior of the straight homotopy have separate
differentiability hypotheses. This makes the formula applicable to maps
for which absolute continuity of the image measure is known only almost
everywhere in the parameter.
-/

open Set MeasureTheory
open scoped ContDiff NNReal

namespace Dar.Gibbs
open Competitor

noncomputable section

variable {n k : ℕ}

def weakPull (Γ : E n → E n) (β : E n → E n [⋀^Fin k]→L[ℝ] ℝ)
    (x : E n) : E n [⋀^Fin k]→L[ℝ] ℝ :=
  (β (Γ x)).compContinuousLinearMap (fderiv ℝ Γ x)

def linearPath (Q : E n → E n) (s : ℝ) (y : E n) :=
  (1-s) • y + s • Q y

def linearPart (Q : E n → E n) (s : ℝ) (y : E n) : E n →L[ℝ] E n :=
  (1-s) • ContinuousLinearMap.id ℝ (E n) + s • fderiv ℝ Q y

def WeakHomotopy (n k : ℕ) : Prop :=
  ∀ {J U : Set (E n)}, IsCompact J → IsOpen U →
    ∀ {Γ Q : E n → E n} {K : ℝ≥0}, LipschitzWith K Γ → LocallyLipschitz Q →
    (∀ s ∈ Icc (0:ℝ) 1, ∀ y ∈ J, Γ (linearPath Q s y) ∈ U) →
    (∀ᵐ y ∂volume.restrict J, DifferentiableAt ℝ Γ y) →
    (∀ᵐ y ∂volume.restrict J, DifferentiableAt ℝ Γ (Q y)) →
    (∀ᵐ s ∂volume.restrict (Icc (0:ℝ) 1),
      ∀ᵐ y ∂volume.restrict J, DifferentiableAt ℝ Γ (linearPath Q s y)) →
    ∀ (β : E n → E n [⋀^Fin (k+1)]→L[ℝ] ℝ),
      ContDiffOn ℝ ∞ β U → (∀ x ∈ U, extDeriv β x = 0) →
    ∀ (φ : E n → ℝ), ContDiff ℝ ∞ φ → tsupport φ ⊆ J →
    ∀ (e : Fin (k+1) → E n),
      (∫ y in J, φ y * (weakPull Γ β (Q y) (fderiv ℝ Q y ∘ e) - weakPull Γ β y e)) =
      -(∫ s in Icc (0:ℝ) 1, ∫ y in J, ∑ i : Fin (k+1),
        (-1:ℝ)^i.val * fderiv ℝ φ y (e i) *
          weakPull Γ β (linearPath Q s y)
            (Fin.cons (Q y-y) (linearPart Q s y ∘ e ∘ i.succAbove)))

end

end Dar.Gibbs
