module

public import Dar.AnnulusParameter

@[expose] public section

/-!
# Annular integration by normals and by radial projection
-/

open MeasureTheory Metric Convex ConvexBody Filter Set Topology
open scoped Pointwise ENNReal RealInnerProductSpace

namespace Dar.Boundary

open Competitor

noncomputable section

variable {n : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {a b s : ℝ}

variable (hn : 2 ≤ n) (hi : (0:E n) ∈ interior (K : Set (E n))) (hs : 0 < s)
  (he : K = Y+s • unitBall n) (ha : 0 < a) {g : E n → ℝ}

include hi hs he in
private theorem push_ae (a b : ℝ) :
    (gradientParameter hi hs he).push =ᵐ[RadialParameter.base K a b]
      fun p => ψ K p.1 p.2 :=
  (RadialParameter.base_ae K a b).mono fun p hp => gradient_push hi hs he hp.1 p.2

include hn hi hs he ha in
theorem ψ_ae_iff (_hb : a ≤ b) {p : E n → Prop} (hp : MeasurableSet {y | p y}) :
    (∀ᵐ y ∂volume.restrict (annulus K a b), p y) ↔
      ∀ᵐ q ∂(surf K).prod (volume.restrict (Icc a b)), p (ψ K q.1 q.2) := by
  refine ((gradientParameter hi hs he).ae_iff (b := b) hn hi ha hp).trans ?_
  exact eventually_congr ((push_ae hi hs he a b).mono fun _ h => iff_of_eq (congrArg p h))

include hn hi hs he ha in
theorem ψ_integrable_iff (_hb : a ≤ b) (hg : Measurable g) :
    IntegrableOn g (annulus K a b) ↔
      Integrable (fun p : E n × ℝ => g (ψ K p.1 p.2))
        ((surf K).prod (volume.restrict (Icc a b))) := by
  refine ((gradientParameter hi hs he).integrable_iff (b := b) hn hi ha
    hg.aestronglyMeasurable).trans ?_
  exact integrable_congr ((push_ae hi hs he a b).mono fun _ h => congrArg g h)

include hn hi hs he ha in
theorem ψ_integral (_hb : a ≤ b) (hg : IntegrableOn g (annulus K a b)) :
    Integrable (fun p : E n × ℝ => g (ψ K p.1 p.2))
      ((surf K).prod (volume.restrict (Icc a b))) ∧
      (∫ y in annulus K a b, g y) = ∫ x, (∫ t in Icc a b,
        ⟪(normal K x).val,x⟫^(n+1)*t^(n-1)*g (ψ K x t)) ∂surf K := by
  obtain ⟨h,heq⟩ := (gradientParameter hi hs he).integral (b := b) hn hi ha hg
  refine ⟨h.congr ((push_ae hi hs he a b).mono fun _ h => congrArg g h),
    heq.trans (integral_congr_ae ?_)⟩
  filter_upwards [ae_frontier K] with x hx
  simp only [gradient_jac hi hs he hx,gradient_push hi hs he hx]

include hn hi hs he ha in
theorem gauge_ae_iff (_hb : a ≤ b) {p : E n → Prop} (hp : MeasurableSet {y | p y}) :
    (∀ᵐ y ∂volume.restrict (gaugeBand K a b), p y) ↔
      ∀ᵐ q ∂(surf K).prod (volume.restrict (Icc a b)), p (q.2 • q.1) := by
  have h := (gaugeParameter hi hs he).ae_iff (b := b) hn hi ha hp
  simp only [gauge_push] at h
  exact h

include hn hi hs he ha in
theorem gauge_integrable_iff (_hb : a ≤ b) (hg : Measurable g) :
    IntegrableOn g (gaugeBand K a b) ↔
      Integrable (fun p : E n × ℝ => g (p.2 • p.1))
        ((surf K).prod (volume.restrict (Icc a b))) := by
  refine ((gaugeParameter hi hs he).integrable_iff (b := b) hn hi ha
    hg.aestronglyMeasurable).trans ?_
  exact integrable_congr (Eventually.of_forall fun p => congrArg g (gauge_push hi hs he p))

include hn hi hs he ha in
theorem gauge_integral (_hb : a ≤ b) (hg : IntegrableOn g (gaugeBand K a b)) :
    Integrable (fun p : E n × ℝ => g (p.2 • p.1))
      ((surf K).prod (volume.restrict (Icc a b))) ∧
      (∫ y in gaugeBand K a b, g y) = ∫ x, (∫ t in Icc a b,
        ⟪(normal K x).val,x⟫*t^(n-1)*g (t • x)) ∂surf K := by
  obtain ⟨h,heq⟩ := (gaugeParameter hi hs he).integral (b := b) hn hi ha hg
  refine ⟨h.congr (Eventually.of_forall fun p => congrArg g (gauge_push hi hs he p)),
    heq.trans (integral_congr_ae ?_)⟩
  filter_upwards [ae_frontier K] with x hx
  simp only [gauge_jac hi hs he hx,gauge_push]

end

end Dar.Boundary
