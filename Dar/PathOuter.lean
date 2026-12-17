module

public import Dar.PathInner

@[expose] public section

/-!
# Smoothing the outer map of the homotopy

The evaluation points are now fixed. The three differentiability
conditions give the convergence of the two traces and of the flux.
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
theorem outer_identity (hΓ : LipschitzWith K Γ) (hQ : LipschitzWith M Q)
    (h₀ : ∀ᵐ y ∂volume.restrict J, DifferentiableAt ℝ Γ y)
    (h₁ : ∀ᵐ y ∂volume.restrict J, DifferentiableAt ℝ Γ (Q y))
    (hₜ : ∀ᵐ s ∂volume.restrict interval,
      ∀ᵐ y ∂volume.restrict J, DifferentiableAt ℝ Γ (linearPath Q s y)) :
    Identity Γ Q β φ e J := by
  obtain ⟨γ,hγ,hγl,hγconv,hγd⟩ := smooth_lip hΓ
  have H : Limit J U Γ Q γ (fun _ => Q) K M :=
    ⟨hJ,hU,hΓ,hQ,hpath,hγl,fun _ => hQ,hγconv,Metric.tendstoUniformly_iff.mpr
      (fun _ hε => Eventually.of_forall fun _ _ => by simpa using hε)⟩
  have h (s : ℝ) (y : E n) (hy : DifferentiableAt ℝ Γ (linearPath Q s y)) :
      Converges Γ Q γ (fun _ => Q) s y :=
    H.sample_tendsto (s := s) (y := y) tendsto_const_nhds (hγd _ hy)
  refine H.identity hβ.continuousOn hφ ?_ ?_ ?_ (H.in_domain.mono fun i hi =>
    inner_identity hJ hU hi β hβ hc φ hφ hs e (hγ i) (hγl i) hQ)
  · exact h₀.mono fun y hy => h 0 y (by simpa [linearPath] using hy)
  · exact h₁.mono fun y hy => h 1 y (by simpa [linearPath] using hy)
  · exact hₜ.mono fun s ht => ht.mono (h s)

end Dar.Gibbs.Path
