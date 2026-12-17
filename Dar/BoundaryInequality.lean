module

public import Dar.BoundaryRate
public import Dar.BoundaryMinimax
public import Dar.BoundaryTranslate

@[expose] public section

/-!
# A common maximum position for boundary variations

The rate estimate first supplies a position for each triple of tests.
Minimax gives a single position, and a translation brings the
intersection back to the original body.
-/

open MeasureTheory Set Metric ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary
open Competitor Cut Perturbed

variable {n : ℕ} {K L C : ConvexBody (E n)} {F G : U n × E n → ℝ}
    {μ ν : Measure (U n)}

variable [NeZero n] {ρ ξ : Measure (U n × E n)}

variable {w ε : ℝ} {K₀ L₀ : ConvexBody (E n)}

def BoundaryBound (w ε : ℝ) (K₀ L₀ K L : ConvexBody (E n))
    (ρ ξ : Measure (U n × E n)) (p : E n × E n) : Prop :=
  ∀ F G H : U n × E n → ℝ, Test F → Test G → Test H →
    (∀ (u : U n) (x y : E n), H (u,x+y) ≤ F (u,x) + G (u,y)) →
    ratio w ε K₀ L₀ K L * (∫ z, H (z.1,z.2 - σ ε (K+L) • z.1.val) ∂joint (Z ε (K+L))) +
      (2*w-1)*(v K*v L)^w * cost ρ ξ F G p ≤
      prefactor w ε K L / volume.real (K : Set (E n)) * (∫ z, F z ∂joint K) +
      prefactor w ε K L / volume.real (L : Set (E n)) * (∫ z, G z ∂joint L)

theorem boundary_position (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1) (hε : 0 ≤ ε)
    (hmin : Minimizer w ε K₀ L₀ K L) (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (hc : Contacts K L C μ ν) (hj : joint C = ρ + ξ)
    (hρ : ρ.map Prod.fst = μ) (hξ : ξ.map Prod.fst = ν) :
    ∃ p ∈ positions K L C, BoundaryBound w ε K₀ L₀ K L ρ ξ p := by
  have hk := interior_mono (hi.subset.trans inter_subset_left) hc.inside
  have hl := interior_mono (hi.subset.trans inter_subset_right) hc.inside
  have hd : 0 ≤ (2*w-1)*(v K*v L)^w :=
    mul_nonneg (by linarith) (Real.rpow_nonneg hmin.toNormalized.product_pos.le _)
  unfold BoundaryBound
  apply common_position hn hc.inside hi hj (interior_Z_sum hk hl ε) hd
  intro F G H hF hG hH hle
  obtain ⟨M⟩ := moving_exists hn hmin.toNormalized hk hl hF hG
  obtain ⟨φ,a,z,hφ,hp,hz,ht,_⟩ := M.limit_position hn hmin.toNormalized hc
  let R := cost ρ ξ F G (a,a-z) / n
  have hmax : ∀ q < R, ∀ᶠ i in atTop, ∀ x : E n,
      volume.real ((vary K F (M.t (φ i)) : Set (E n)) ∩
        (x +ᵥ (vary L G (M.t (φ i)) : Set (E n)))) ≤ (1 - M.t (φ i) * q)^n := by
    intro q hq
    filter_upwards [M.rate hn hc hj hρ hξ hF hG hp hz ht hq] with i hi'
    intro x
    apply (M.maximal (φ i) x).trans
    rw [← v_pow (by omega : 0 < n)]
    exact pow_le_pow_left₀ (v_nonneg _) hi' n
  refine ⟨_,hp,?_⟩
  have h := boundary_lower hn hw hw' hε hmin hk hl hF hG hH hle
    (fun i => M.pos (φ i)) (M.tendsto.comp hφ.tendsto_atTop) hmax
  unfold R at h
  rwa [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at h

/-- Proposition B.4, in the normalization where all three coefficients
are multiplied by the positive denominator of the quotient. -/
theorem boundary_inequality (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1) (hε : 0 ≤ ε)
    (hmin : Minimizer w ε K₀ L₀ K L) (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (hc : Contacts K L C μ ν) (hj : joint C = ρ + ξ)
    (hρ : ρ.map Prod.fst = μ) (hξ : ξ.map Prod.fst = ν) :
    ∃ p ∈ positions K L C, Minimizer w ε K₀ L₀ (-p.1 +ᵥ K) (-p.2 +ᵥ L) ∧
      (C : Set (E n)) = (↑(-p.1 +ᵥ K) : Set (E n)) ∩ ↑(-p.2 +ᵥ L) ∧
      BoundaryBound w ε K₀ L₀ (-p.1 +ᵥ K) (-p.2 +ᵥ L) ρ ξ 0 := by
  obtain ⟨p,hp,h⟩ := boundary_position hn hw hw' hε hmin hi hc hj hρ hξ
  have hk := interior_mono (hi.subset.trans inter_subset_left) hc.inside
  have hl := interior_mono (hi.subset.trans inter_subset_right) hc.inside
  exact ⟨p,hp,translate_position hn hmin hk hl hi hp h⟩

end Dar.Boundary
