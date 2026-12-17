module

public import Dar.WeightedField
public import Dar.ActionMinimum

@[expose] public section

/-!
# Compact regularizations and the lower estimate for the minimum

The approximating forms may depend on the test form. For a fixed
test we only need compactness of a single sequence of localized
fields. Its limit need not come from a smooth form.
-/

open Set Metric ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal Manifold
namespace Dar.Boundary.Smoothing
open Competitor Vanishing

variable {n k : ℕ} [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]
  {A : Opens (U n)} {J S : Set (U n)} {f q : U n → ℝ}
  {s : ℝ} {Y : ConvexBody (E n)} {X : ℕ → ConvexBody (E n)} {t : ℕ → ℝ}
  {B : ℝ}

private theorem cauchy_discriminant {x y z : ℝ}
    (h : ∀ r : ℝ, 0 ≤ (1-r)^2*x + 2*r*(1-r)*z + r^2*y) :
    z^2 ≤ y*x := by
  have hd := discrim_le_zero (a:=x-2*z+y) (b:=2*z-2*x) (c:=x)
    (fun r => by linarith only [h r])
  rw [discrim] at hd
  linarith only [hd]

theorem Weight.positive (a : Weight A J q)
    (hn : 2 ≤ n) (hs : 0 < s) (hi : (interior (↑(Y+s • unitBall n) : Set (E n))).Nonempty)
    (ξ : closedForms (𝓡 (n-1)) A k) :
    0 ≤ action (Y+s • unitBall n) Y q univ (normalVector ξ) := by
  rw [mixed_self]
  apply integral_nonneg_of_ae
  filter_upwards [curvature_positive_ae_joint hn hs hi k] with z hz
  exact mul_nonneg (a.nonneg _) (hz.2 _)

theorem Weight.cauchy (a : Weight A J q)
    (hn : 2 ≤ n) (hs : 0 < s) (hi : (interior (↑(Y+s • unitBall n) : Set (E n))).Nonempty)
    {η : closedForms (𝓡 (n-1)) A k}
    (h : action (Y+s • unitBall n) Y q univ (normalVector η) ≤ B)
    (ξ : closedForms (𝓡 (n-1)) A k) :
    (∫ z, mixed Y q η ξ z ∂joint (Y+s • unitBall n)) ≤
      Real.sqrt (B * action (Y+s • unitBall n) Y q univ (normalVector ξ)) := by
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (a.positive hn hs hi ξ))
  apply cauchy_discriminant
  intro r
  rw [← action_mix hn hs rfl hi a.continuous a.compact a.sub a.zero]
  exact a.positive hn hs hi _

/-- Regularity needed of the auxiliary closed forms. Their energy is
uniformly bounded, while only a single mixed test is prescribed. -/
def Regularizes (a : Weight A J q) (X : ℕ → ConvexBody (E n)) (t : ℕ → ℝ)
    (hk : 1 ≤ k) (η : ℕ → closedForms (𝓡 (n-1)) A k) : Prop :=
  ∃ C : ℝ, ∀ ξ : closedForms (𝓡 (n-1)) A k, ∀ ε : ℝ, 0 < ε →
    ∃ (ψ : ℕ → ℕ) (w : ℕ → closedForms (𝓡 (n-1)) A k) (v : C(U n,Blade n k)),
      StrictMono ψ ∧ Tendsto (fun i => a.field (w i)) atTop (𝓝 v) ∧
      ∀ᶠ i in atTop, periods (𝓡 (n-1)) A hk (w i) = periods (𝓡 (n-1)) A hk (η (ψ i)) ∧
        action (X (ψ i)+t (ψ i) • unitBall n) (X (ψ i)) q univ (normalVector (w i)) ≤ C ∧
        (∫ z, mixed (X (ψ i)) q (w i) ξ z ∂joint (X (ψ i)+t (ψ i) • unitBall n)) ≤
          (∫ z, mixed (X (ψ i)) q (η (ψ i)) ξ z ∂joint (X (ψ i)+t (ψ i) • unitBall n)) + ε

set_option maxHeartbeats 1000000 in
theorem Regularizes.transfer {a : Weight A J q} {hk : 1 ≤ k}
    {η : ℕ → closedForms (𝓡 (n-1)) A k} (h : Regularizes a X t hk η)
    (hn : 2 ≤ n) (hk' : k ≤ n-1) (hs : 0 < s)
    (hi : (0:E n) ∈ interior (↑(Y+s • unitBall n) : Set (E n)))
    (hX : Tendsto X atTop (𝓝 Y)) (ht : Tendsto t atTop (𝓝 s))
    {φ : Module.Dual ℝ (singularGroup k A)}
    (hS : IsCompact S) (h₁ : ∀ u ∈ S, q u = f u ^ (k+1)) (hB : 0 ≤ B)
    (he : ∀ᶠ i in atTop, periods (𝓡 (n-1)) A hk (η i) = φ ∧
      action (X i+t i • unitBall n) (X i) q univ (normalVector (η i)) ≤ B) :
    minimum (Y+s • unitBall n) Y f S hk φ ≤ ENNReal.ofReal B := by
  obtain ⟨C,hC⟩ := h
  apply minimum_of_mixed (C:=C+1) hn hs rfl ⟨0,hi⟩ hk φ hS a.continuous a.nonneg
    a.compact a.sub a.zero h₁ hB
  intro ξ ε hε
  have he' : 0 < ε/3 := by positivity
  obtain ⟨ψ,w,v,hψ,hw,hw'⟩ := hC ξ (ε/3) he'
  have hx := hX.comp hψ.tendsto_atTop
  have ht' := ht.comp hψ.tendsto_atTop
  have hq := a.quadratic_limit hn hk' hs hi hx ht' hw
  have hm := a.mixed_limit hn hk' hs hi hx ht' hw ξ
  have hf := ((a.fixed_limit hn hk' hs hi hx ht' ξ).const_mul B).sqrt
  have hp := Convex.eventually_isOriginConvexBody_of_tendsto
    (hx.add (ht'.smul (tendsto_const_nhds (x := unitBall n)))) hi
  obtain ⟨i,⟨hp₁,hp₂,hp₃⟩,⟨hφ,hη⟩,ht₁,hi₁,hQ,hM,hF⟩ :=
    (hw'.and ((hψ.tendsto_atTop.eventually he).and
      ((ht'.eventually (lt_mem_nhds hs)).and (hp.and
        ((hq.eventually (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))).and
          ((hm.eventually (lt_mem_nhds (neg_lt_zero.mpr he'))).and
            (hf.eventually (gt_mem_nhds (lt_add_of_pos_right _ he'))))))))).exists
  have hd := a.cauchy hn ht₁ ⟨0,hi₁.zero_mem_interior⟩ hη ξ
  refine ⟨w i,hp₁.trans hφ,?_,?_⟩
  · simp only [Function.comp_apply] at hQ
    linarith only [hp₂,hQ]
  · simp only [Function.comp_apply] at hM hF hd
    linarith only [hp₃,hd,hM,hF]

end Dar.Boundary.Smoothing
