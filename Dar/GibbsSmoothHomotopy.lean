module

public import Dar.GibbsStripFormula
public import Dar.GibbsStripPath

@[expose] public section

/-!
# A weak homotopy formula for smooth maps

The closed form is required only on a neighborhood of the image
of the compact strip. Neither endpoint map needs to be invertible.
-/

open Set MeasureTheory
open scoped ContDiff

namespace Dar.Gibbs
open Competitor

variable {n k : ℕ} {J U : Set (E n)} {Γ Q : E n → E n}

theorem smooth_homotopy (hJ : IsCompact J) (hU : IsOpen U)
    (hΓ : ContDiff ℝ ∞ Γ) (hQ : ContDiff ℝ ∞ Q)
    (hpath : ∀ s ∈ Icc (0:ℝ) 1, ∀ y ∈ J, Γ (linearPath Q s y) ∈ U)
    (β : E n → E n [⋀^Fin (k+1)]→L[ℝ] ℝ)
    (hβ : ContDiffOn ℝ ∞ β U) (hc : ∀ x ∈ U, extDeriv β x = 0)
    (φ : E n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ J)
    (e : Fin (k+1) → E n) :
    (∫ y in J, φ y * (weakPull Γ β (Q y) (fderiv ℝ Q y ∘ e) - weakPull Γ β y e)) =
      -(∫ s in Icc (0:ℝ) 1, ∫ y in J, ∑ i : Fin (k+1),
        (-1:ℝ)^i.val * fderiv ℝ φ y (e i) *
          weakPull Γ β (linearPath Q s y)
            (Fin.cons (Q y-y) (linearPart Q s y ∘ e ∘ i.succAbove))) := by
  have h := Strip.formula hJ hφ hs (α := Strip.induced Γ Q β) e
    (fun s hm y hy => Strip.induced_smooth hΓ hQ hU hβ (hpath s hm y hy))
    (fun s hm y hy => Strip.induced_closed hΓ hQ hU hβ hc (hpath s hm y hy))
  have h₀ (y) : Strip.induced Γ Q β (0,y) (Strip.frame e) = weakPull Γ β y e := by
    rw [Strip.along_frame hΓ hQ,linearPath,linearPart,sub_zero,one_smul,zero_smul,add_zero]
    apply congrArg (weakPull Γ β y)
    funext i
    simp
  have h₁ (y) : Strip.induced Γ Q β (1,y) (Strip.frame e) =
      weakPull Γ β (Q y) (fderiv ℝ Q y ∘ e) := by
    rw [Strip.along_frame hΓ hQ,linearPath,linearPart,sub_self,zero_smul,one_smul,zero_add]
    apply congrArg (weakPull Γ β (Q y))
    funext i
    simp
  simpa only [h₀,h₁,Strip.along_tilt hΓ hQ] using h

end Dar.Gibbs
