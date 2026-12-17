module

public import Dar.ActionLimit

@[expose] public section

/-!
# Localization of normal representatives

Absorb the square root of the cutoff into the normal field. Its
extension by zero is continuous on the sphere. Polarization then
transfers both the quadratic and the mixed test under simultaneous
convergence of the field and the body.
-/

open Set Metric ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal Manifold
namespace Dar.Boundary.Smoothing
open Competitor Vanishing

variable {n k : ℕ} [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]
  {A : Opens (U n)} {J : Set (U n)} {q : U n → ℝ}

structure Weight (A : Opens (U n)) (J : Set (U n)) (q : U n → ℝ) : Prop where
  compact : IsCompact J
  sub : J ⊆ A
  continuous : Continuous q
  nonneg : ∀ u, 0 ≤ q u
  zero : EqOn q 0 Jᶜ

namespace Weight

variable (a : Weight A J q)

omit [NeZero n] in
theorem continuous_field (a : Weight A J q) (η : closedForms (𝓡 (n-1)) A k) :
    Continuous (fun u => Real.sqrt (q u) • normalVector η u) := by
  obtain ⟨v,hv,he⟩ := extend_blade a.compact A.isOpen a.sub (normalVector_continuous η)
  apply (a.continuous.sqrt.smul hv).congr
  intro u
  by_cases hu : u ∈ J
  · exact congrArg (Real.sqrt (q u) • ·) (he hu)
  · change Real.sqrt (q u) • v u = _
    simp only [show q u = 0 from a.zero hu,Real.sqrt_zero,zero_smul]

noncomputable def field (a : Weight A J q) (η : closedForms (𝓡 (n-1)) A k) :
    C(U n,Blade n k) :=
  ⟨fun u => Real.sqrt (q u) • normalVector η u,a.continuous_field η⟩

omit [NeZero n] in
theorem mix (a : Weight A J q) (η ξ : closedForms (𝓡 (n-1)) A k) (r t : ℝ) :
    a.field (r • η+t • ξ) = r • a.field η + t • a.field ξ := by
  apply ContinuousMap.ext
  intro u
  change Real.sqrt (q u) • normalVector (r • η+t • ξ) u =
    r • (Real.sqrt (q u) • normalVector η u) + t • (Real.sqrt (q u) • normalVector ξ u)
  rw [normalVector_mix,smul_add,smul_comm _ r,smul_comm _ t]

theorem identity (a : Weight A J q) (K Y : ConvexBody (E n)) (η : closedForms (𝓡 (n-1)) A k) :
    action K Y q univ (normalVector η) =
      action K Y (fun _ => 1) univ (a.field η) := by
  apply setIntegral_congr_fun (MeasurableSet.univ.preimage measurable_fst)
  intro z _
  dsimp only [field,ContinuousMap.coe_mk]
  have he (x y : Blade n k) (r : ℝ) : ⟪r • x,r • y⟫ = r*(r*⟪x,y⟫) :=
    (real_inner_smul_left ..).trans (congrArg (r * ·) (real_inner_smul_right ..))
  rw [map_smul,he,one_mul,← mul_assoc,Real.mul_self_sqrt (a.nonneg _)]

variable {s : ℝ} {Y : ConvexBody (E n)} {X : ℕ → ConvexBody (E n)} {t : ℕ → ℝ}
  {w : ℕ → closedForms (𝓡 (n-1)) A k} {v : C(U n,Blade n k)}

theorem quadratic_limit (a : Weight A J q)
    (hn : 2 ≤ n) (hk : k ≤ n-1) (hs : 0 < s)
    (hi : (0:E n) ∈ interior (↑(Y+s • unitBall n) : Set (E n)))
    (hX : Tendsto X atTop (𝓝 Y)) (ht : Tendsto t atTop (𝓝 s))
    (hw : Tendsto (fun i => a.field (w i)) atTop (𝓝 v)) :
    Tendsto (fun i => action (X i+t i • unitBall n) (X i) q univ (normalVector (w i)) -
        action (Y+s • unitBall n) Y q univ (normalVector (w i))) atTop (𝓝 0) := by
  simp only [a.identity]
  have h₁ := tendsto_field hn hk hs hi hX ht hw
  have h₂ := tendsto_field hn hk hs hi tendsto_const_nhds tendsto_const_nhds hw
  simpa only [sub_self] using h₁.sub h₂

theorem fixed_limit (a : Weight A J q)
    (hn : 2 ≤ n) (hk : k ≤ n-1) (hs : 0 < s)
    (hi : (0:E n) ∈ interior (↑(Y+s • unitBall n) : Set (E n)))
    (hX : Tendsto X atTop (𝓝 Y)) (ht : Tendsto t atTop (𝓝 s))
    (ξ : closedForms (𝓡 (n-1)) A k) :
    Tendsto (fun i => action (X i+t i • unitBall n) (X i) q univ (normalVector ξ))
      atTop (𝓝 (action (Y+s • unitBall n) Y q univ (normalVector ξ))) := by
  rw [a.identity]
  simp only [a.identity]
  exact tendsto_field hn hk hs hi hX ht tendsto_const_nhds

set_option maxHeartbeats 720000 in
theorem mixed_limit (a : Weight A J q)
    (hn : 2 ≤ n) (hk : k ≤ n-1) (hs : 0 < s)
    (hi : (0:E n) ∈ interior (↑(Y+s • unitBall n) : Set (E n)))
    (hX : Tendsto X atTop (𝓝 Y)) (ht : Tendsto t atTop (𝓝 s))
    (hw : Tendsto (fun i => a.field (w i)) atTop (𝓝 v))
    (ξ : closedForms (𝓡 (n-1)) A k) :
    Tendsto (fun i => (∫ z, mixed (X i) q (w i) ξ z ∂joint (X i+t i • unitBall n)) -
        ∫ z, mixed Y q (w i) ξ z ∂joint (Y+s • unitBall n)) atTop (𝓝 0) := by
  have hm : Tendsto (fun i => a.field ((1-1/2:ℝ) • ξ+(1/2:ℝ) • w i)) atTop
      (𝓝 ((1-1/2:ℝ) • a.field ξ + (1/2:ℝ) • v)) := by
    simp only [a.mix]
    exact tendsto_const_nhds.add (tendsto_const_nhds.smul hw)
  have h₁ := a.quadratic_limit hn hk hs hi hX ht hm
  have h₂ := a.quadratic_limit hn hk hs hi hX ht hw
  have h₃ := a.quadratic_limit hn hk hs hi hX ht
    (w := fun _ => ξ) (v := a.field ξ) tendsto_const_nhds
  have hd := ((h₁.const_mul 2).sub (h₂.const_mul (1/2))).sub (h₃.const_mul (1/2))
  simp only [mul_zero,sub_zero] at hd
  apply hd.congr'
  filter_upwards [ht.eventually (lt_mem_nhds hs),Convex.eventually_isOriginConvexBody_of_tendsto
    (hX.add (ht.smul (tendsto_const_nhds (x := unitBall n)))) hi] with i ht' hi'
  simp only [action_mix hn ht' rfl ⟨0,hi'.zero_mem_interior⟩ a.continuous a.compact a.sub a.zero,
    action_mix hn hs rfl ⟨0,hi⟩ a.continuous a.compact a.sub a.zero]
  ring

end Weight
end Dar.Boundary.Smoothing
