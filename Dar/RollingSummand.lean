module

public import Dar.RollingJensen
public import Dar.RollingCompare
public import Dar.PolarComparison

@[expose] public section

/-!
# The ball summand criterion

Suppose the area measure of K dominates a positive multiple of the
area measure of K + L + σB, with σ positive. Comparison of the two
Monge–Ampère measures gives an almost-everywhere lower bound for the
second differences of the potential of K. Strong convexity then gives
a positive ball summand.
-/

open Set ConvexBody Convex MeasureTheory TauCeti
open scoped Pointwise

namespace Dar.Rolling
open Competitor

variable {n : ℕ} {K L : ConvexBody (E n)} {σ c : ℝ}

private theorem enlarged_interior (hK : (0 : E n) ∈ interior (K : Set (E n)))
    (hL : (0 : E n) ∈ L) (σ : ℝ) :
    (0 : E n) ∈ interior (↑(K + L + σ • unitBall n) : Set (E n)) := by
  apply interior_mono (s := (K : Set (E n))) _ hK
  intro x hx
  rw [coe_add, coe_add, coe_smul]
  exact ⟨x, ⟨x, hx, 0, hL, add_zero x⟩, 0,
    ⟨0, interior_subset (zero_mem_interior_unitBall n), smul_zero σ⟩, add_zero x⟩

/-- A Monge–Ampère comparison for squared support functions implies a
ball summand. -/
theorem summand_of_MA (hn : 0 < n) (hK : (0 : E n) ∈ interior (K : Set (E n)))
    (hL : (0 : E n) ∈ L) (hσ : 0 < σ) {d : ℝ} (hd : 0 < d)
    (h : ENNReal.ofReal d • mongeAmpereMeasure volume
      (fun x => (F (K + L + σ • unitBall n) x : EReal)) ≤
      mongeAmpereMeasure volume (fun x => (F K x : EReal))) :
    ∃ (s : ℝ) (Y : ConvexBody (E n)), 0 < s ∧ K = Y + s • unitBall n := by
  have hk : (0 : E n) ∈ K := interior_subset hK
  obtain ⟨a, b, ha, hb, hcomp⟩ := diff_compare hk hL hσ
  obtain ⟨m, hm, hm'⟩ := ae_diff_lower hn (convex_F hk)
    (potential_convex (enlarged_interior hK hL σ)) (continuous_F _) (continuous_F _)
    hd ha hb h hcomp
  exact summand_of_strong hn hK (half_pos hm)
    (strong_of_ae_second (convex_F hk) (continuous_F K) hm hm')

/-- The surface area comparison in the perturbed problem forces a
positive Euclidean ball summand. -/
theorem summand (hn : 2 ≤ n) (hK : (0 : E n) ∈ interior (K : Set (E n)))
    (hL : (0 : E n) ∈ interior (L : Set (E n))) (hσ : 0 < σ) (hc : 0 < c)
    (h : ENNReal.ofReal c • areaMeasure (n-1) (K + L + σ • unitBall n) ≤
      areaMeasure (n-1) K) :
    ∃ (s : ℝ) (Y : ConvexBody (E n)), 0 < s ∧ K = Y + s • unitBall n := by
  have hl : (0 : E n) ∈ L := interior_subset hL
  obtain ⟨d, hd, hd'⟩ := compare_MA hn hK (enlarged_interior hK hl σ) hc h
  exact summand_of_MA (by omega) hK hl hσ hd hd'

end Dar.Rolling
