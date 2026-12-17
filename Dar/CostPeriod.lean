module

public import Dar.BallOrder

@[expose] public section

/-!
# Compact period bounds for the actual curvature integrals

The ball summand controls the energy of the representative on the
normal sphere. This supplies the period inequality before taking
the infimum and needs no analogue of the representative on the
second boundary.
-/

open TauCeti
open scoped Manifold
open MeasureTheory Set ConvexBody Filter Topology TopologicalSpace
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Dar.Boundary.RegularPair
open Competitor Perturbed Vanishing

variable {n k : ℕ} [NeZero n] {w ε b : ℝ} {K₀ L₀ A B : ConvexBody (E n)}
  {s t γ : ℝ} {o : E n} {P : RegularPair w ε K₀ L₀}

variable [Fact (Module.finrank ℝ (E n) = n-1+1)]

theorem smooth_period (hn : 2 ≤ n) (hs : 0 < s) (he : P.K = A+s • unitBall n)
    (B : ConvexBody (E n)) (o : E n) (γ : ℝ) (hk : 1 ≤ k) (hkm : k ≤ n-1) :
    (P.smoothCosts A B o γ hk).PeriodBound := by
  intro φ z
  let D := P.normalDomain o γ
  let q := fun u => P.levelGap o γ u ^ (k+1)
  have hq : Continuous q := (P.continuous_levelGap o γ).pow _
  have hp : ∀ u ∈ D, 0 < q u := fun _ hu => pow_pos (levelGap_pos.mpr hu) _
  obtain ⟨S,hS,hsub,C,hC,h⟩ := normal_period (radialOrientation D hkm) hk φ z hq hp
  let a := (s/2)^(n-1) * ((s/2)^k)⁻¹
  have ha : 0 < a := by unfold a; positivity
  refine ⟨⟨S,hS,hsub⟩,C * ENNReal.ofReal a⁻¹,ENNReal.mul_lt_top hC ENNReal.ofReal_lt_top,?_⟩
  rintro _ ⟨η,hη,rfl⟩
  apply (h η hη).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ zero_le
  change _ ≤ ENNReal.ofReal a⁻¹ * P.localEnergy o γ A (joint P.K) S (normalVector η)
  have hm := ball_compact_order hn (by omega : k ≤ n) ⟨0,P.originK⟩ hs he hS hq
    (fun u hu => (hp u (hsub hu)).le) ((normalVector_continuous η).mono hsub)
  rw [ball_integral hn (half_pos hs) hS.measurableSet hsub η] at hm
  unfold localEnergy
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
  apply ENNReal.ofReal_le_ofReal
  exact (le_inv_mul_iff₀ ha).mpr hm

end Dar.Boundary.RegularPair
