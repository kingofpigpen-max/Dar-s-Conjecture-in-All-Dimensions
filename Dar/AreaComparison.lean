module

public import Dar.AreaDensity
public import Dar.StationaryDensity
public import Dar.AreaScalar

@[expose] public section

/-!
# The surface area of a maximum intersection at a minimum

Combine the density theorem with the pointwise Euler equations. No
smoothness of any of the four bodies is assumed.
-/

open Convex MeasureTheory Set
open scoped Pointwise

namespace Dar
open Competitor

variable {j : ℕ} {w : ℝ} {P : Bodies (j+1)} {K L C : ConvexBody (E (j+1))}

/-- Lemma 4.1. The comparison constant depends only on the best value
in the current dimension and the weight. -/
theorem Competitor.Position.area_comparison (pos : Position P K L C)
    (hj : 1 ≤ j) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w (j+1) P) :
    let c := ENNReal.ofReal ((model.data w).D (j+1) ^ (1 / (2*w-1)))
    area C ≤ c • area K ∧ area C ≤ c • area L := by
  have : IsFiniteMeasure (area K) := isFiniteMeasure_lpSurfaceAreaMeasure 1 K
  have : IsFiniteMeasure (area L) := isFiniteMeasure_lpSurfaceAreaMeasure 1 L
  have : IsFiniteMeasure (area C) := isFiniteMeasure_lpSurfaceAreaMeasure 1 C
  obtain ⟨μ,ν,hc,hc'⟩ := pos.contacts (Nat.succ_pos j)
  obtain ⟨Z,fi,hK,hL,hD,hC,_,_,he⟩ :=
    pos.euler_densities (Nat.succ_pos j) model hw hw' hp hc hc'
  have hi := pos.inside
  rw [pos.inter,interior_inter] at hi
  have hd := surface_density hj hi.1 hi.2 Z hK hL hD
  let r := (model.data w).D (j+1) ^ (1 / (2*w-1))
  have hb := model.best_bounds hw hw' (Nat.succ_pos j)
  have hr : 0 ≤ r := Real.rpow_nonneg (hb.1.le.trans hb.2.1) _
  have hh : ∀ᵐ u ∂Z, ((area C).rnDeriv Z u).toReal ≤ r *
      min ((area K).rnDeriv Z u).toReal ((area L).rnDeriv Z u).toReal := by
    filter_upwards [he,hd] with u hu hd'
    obtain ⟨h₁,h₂,hs,_⟩ := hu
    exact area_scalar hj hw hw' hp ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hs h₁ h₂ hd'
  exact ⟨density_to_measure hC hK hr (hh.mono fun _ h =>
    h.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hr)),
    density_to_measure hC hL hr (hh.mono fun _ h =>
    h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hr))⟩

end Dar
