module

public import Dar.GaugeSequence
public import Dar.FieldBounds
public import Dar.FieldStability
public import Dar.FieldApprox
public import Dar.GibbsCompact
public import Dar.ShellRepresentative
public import Dar.ShellResidual

@[expose] public section

/-!
# Weak lower stability of the normal energy

Fix a test form. A compact family of uniformly rounded bodies
determines a common radial band. On that band choose one Gibbs
scale for the mixed test, and then pass to a uniformly convergent
subsequence on the support of the cutoff. The energy bound is
independent of both the choice of test and its accuracy.
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Metric
open scoped ContDiff RealInnerProductSpace Pointwise NNReal Manifold Topology

namespace Dar.Boundary.Smoothing
open Competitor Vanishing Gibbs Forms.Projective.Pole

set_option maxHeartbeats 1000000 in
theorem field_regularity (n : ℕ) [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]
    (hn : 2 ≤ n) : FieldRegularity n := by
  intro A J D q w hnJ hD hJD hDA _ k hk hk' Y s hs hi X t hX ht η M hM hη
  apply ApproxRegularizes.regularizes _ hn (by omega) hs hi hX ht
  obtain ⟨u,hu⟩ := hnJ
  let a₀ : A := ⟨u,w.sub hu⟩
  obtain ⟨B,hB,hJB,hBD⟩ := exists_compact_between w.compact isOpen_interior hJD
  have hBA := hBD.trans (interior_subset.trans hDA)
  obtain ⟨r,R,τ,S,hτ,hS,P,hseq⟩ := gauge_sequence hs hi hX ht hη
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let p : ℕ → S := fun i => ⟨X (τ i) + t (τ i) • unitBall n,(hseq i).1⟩
  let K : ℕ → ConvexBody (E n) := fun i => (p i).val
  have he (i : ℕ) : K i = X (τ i)+t (τ i) • unitBall n := rfl
  have hts (i : ℕ) : 0 < t (τ i) := P.small.trans_le (hseq i).2.1
  obtain ⟨a,b,d,ha,hb,hd,hσ⟩ := P.scales hB hBD hDA
  let W := fun i => rayDomain (K i) a b D
  have hW (i : ℕ) : IsCompact (W i) := P.domain_compact (p i) ha hD
  obtain ⟨L,G,hL,_,h⟩ := ray_restriction n k hn hk hk' P.small P.large ha hb hM
  choose α g hα hg hc hl heq using fun i =>
    h (hseq i).2.1 (he i) (P.ball (p i)) (P.outside (p i))
      (hseq i).2.2.1 (hseq i).2.2.2.1 hD hDA (hW i) a₀ (η (τ i)) (hseq i).2.2.2.2
  obtain ⟨C,hC⟩ := w.average_action hn k P.small P.large G
  refine ⟨C,?_⟩
  intro ξ ε hε
  obtain ⟨e,hε',hm⟩ := P.residual hn hk w hB hJB hDA a₀ ξ G hε
  let l := min d e
  have hl' : 0 < l := lt_min hd hε'
  have σ (i : ℕ) : Scale (K i) A B D a b l := hσ l ⟨hl',min_le_left _ _⟩ (p i)
  have hw (i : ℕ) : W i ⊆ closedBall (0:E n) b :=
    fun _ hy => mem_closedBall_zero_iff.mpr hy.2.1
  obtain ⟨ψ,v,hψ,hv⟩ := P.parameter.average_subsequence P.potential hl' p W α hW hc hw hL hl
    (J:=J) (fun i x hx z hz => (σ i).radius_mem z hz x (interior_subset (hJB hx)))
  refine ⟨τ ∘ ψ,fun i => Gibbs.average (potential (K (ψ i))) l (α (ψ i)),v,
    hτ.comp hψ,hv,Eventually.of_forall fun i => ?_⟩
  let j := ψ i
  refine ⟨?_,hC (hseq j).2.1 (he j) (P.ball (p j)) (P.outside (p j)) hl' (hα j) (hg j),
    hm l ⟨hl',min_le_right _ _⟩ (p j) (hts j) (he j) ha (σ j)
      (η (τ j)) (hα j) (hg j) (heq j)⟩
  intro δ hδ
  obtain ⟨θ,hθ,ht'⟩ := (σ j).represent (P.origin (p j)) (hts j) (he j)
    (hseq j).2.2.1 (hseq j).2.2.2.1 hB hBA hk a₀ (η (τ j)) (heq j) hδ
  exact ⟨θ,hθ,fun x hx => ht' x (interior_subset (hJB hx))⟩

theorem lower_stable_of_round {n : ℕ} [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]
    (hn : 2 ≤ n) {Y : ConvexBody (E n)} {s : ℝ} (hs : 0 < s)
    (hi : (0:E n) ∈ interior (↑(Y+s • unitBall n) : Set (E n))) :
    LowerStable (Y+s • unitBall n) Y s :=
  lower_stable hn (field_regularity n hn) hs hi

end Dar.Boundary.Smoothing
