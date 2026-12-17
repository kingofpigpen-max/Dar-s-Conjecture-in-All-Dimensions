module

public import Dar.PathConvergence
public import Dar.SmoothLip
public import Dar.GibbsSmoothHomotopy
public import Mathlib.Analysis.Calculus.Rademacher

@[expose] public section

/-!
# Smoothing the inner map of the homotopy

The outer map is fixed and smooth. Its derivative is continuous
along the moving evaluation points, including at both endpoints.
-/

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff NNReal

namespace Dar.Gibbs.Path
open Competitor

variable {n k : ℕ} {Γ Q : E n → E n} {J U : Set (E n)} {K M : ℝ≥0}
  (hJ : IsCompact J) (hU : IsOpen U)
  (hpath : ∀ s ∈ interval, ∀ y ∈ J, Γ (linearPath Q s y) ∈ U)
  (β : Field n k) (hβ : ContDiffOn ℝ ∞ β U) (hc : ∀ x ∈ U, extDeriv β x = 0)
  (φ : E n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ J)
  (e : Fin (k+1) → E n)

include hJ hU hpath hβ hc hφ hs in
theorem smooth_identity (hΓ : ContDiff ℝ ∞ Γ) (hQ : ContDiff ℝ ∞ Q) :
    Identity Γ Q β φ e J := by
  simp only [Identity,boundary,bulk,ends_sample,flux_sample]
  exact smooth_homotopy hJ hU hΓ hQ hpath β hβ hc φ hφ hs e

include hJ hU hpath hβ hc hφ hs in
theorem inner_identity (hΓ : ContDiff ℝ ∞ Γ) (hΓ' : LipschitzWith K Γ)
    (hQ : LipschitzWith M Q) : Identity Γ Q β φ e J := by
  obtain ⟨q,hq,hql,hqconv,hqd⟩ := smooth_lip hQ
  have H : Limit J U Γ Q (fun _ => Γ) q K M :=
    ⟨hJ,hU,hΓ',hQ,hpath,fun _ => hΓ',hql,Metric.tendstoUniformly_iff.mpr
      (fun _ hε => Eventually.of_forall fun _ _ => by simpa using hε),hqconv⟩
  have h (s : ℝ) : ∀ᵐ y ∂volume.restrict J, Converges Γ Q (fun _ => Γ) q s y := by
    filter_upwards [ae_restrict_of_ae (hQ.ae_differentiableAt (μ := volume))] with y hy
    exact H.sample_tendsto (hqd y hy) ((hΓ.continuous_fderiv (by simp)).continuousAt.tendsto.comp
      (H.moving_tendsto s y))
  exact H.identity hβ.continuousOn hφ (h 0) (h 1) (Eventually.of_forall h)
    (H.in_domain.mono fun i hi => smooth_identity hJ hU hi β hβ hc φ hφ hs e hΓ (hq i))

end Dar.Gibbs.Path
