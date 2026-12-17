module

public import Dar.SectionDense

@[expose] public section

/-!
# Midpoint identity for the inverse transverse form

This isolates the input from Appendix I. The common positive range is
taken at any one point of the parameter domain. The transverse field
is only required to agree with actual shapes where they exist.
-/

open Set MeasureTheory ConvexBody
open scoped Pointwise
namespace Dar.Boundary.Chart
open Competitor

def MidpointLaw {n j : ℕ} (F : Frame n j) (K L : ConvexBody (E n))
    (A : Set (U n)) (η : Measure (U n)) (f : U n × (ℝ × F.Vᗮ) → ℝ) : Prop :=
  ∀ᵐ u ∂η, u ∈ A → (∀ z ∈ F.domain K L u, 0 < f (u,z)) →
    ∀ B : ℝ × F.Vᗮ → E j →L[ℝ] E j, Transverse.Joint (F.domain K L u) B →
      EqOn B (F.sample K L u) (F.domain K L u ∩ {z | F.Differentiated K L u z}) →
      ∀ o ∈ F.domain K L u, ∀ x ∈ F.domain K L u, ∀ y ∈ F.domain K L u,
      Transverse.radius (LinearMap.range (B o).toLinearMap) B (midpoint ℝ x y) =
        midpoint ℝ (Transverse.radius (LinearMap.range (B o).toLinearMap) B x)
          (Transverse.radius (LinearMap.range (B o).toLinearMap) B y)

def MidpointInput (n : ℕ) [NeZero n] : Prop :=
  ∀ {j : ℕ} [NeZero j], 2 ≤ n → 2 ≤ j →
  ∀ {F : Frame n j} {K L Y Z : ConvexBody (E n)} {s t δ : ℝ} {A : Set (U n)},
    Site F K L A δ → (∀ u ∈ A, (interior (F.foot (K+L) u)).Nonempty) →
    0 < s → K = Y+s • unitBall n → 0 < t → L = Z+t • unitBall n →
    ∀ {η : Measure (U n)} [IsFiniteMeasure η], (joint (K+L)).map Prod.fst ≪ η →
      ∀ {f : U n × (ℝ × F.Vᗮ) → ℝ}, Site.Law F K L A η 0 f → MidpointLaw F K L A η f

end Dar.Boundary.Chart
