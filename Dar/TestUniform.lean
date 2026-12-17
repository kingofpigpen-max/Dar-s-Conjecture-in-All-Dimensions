module

public import Dar.TestCost

@[expose] public section

/-!
# A uniform derivative bound for a compact family of tests

The same approximant works for all nearby parameters. Its support
stays admissible by the tube lemma, and its cost remains strictly
below the chosen threshold by dominated convergence.
-/

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Dar.Gibbs.Test
open Competitor

noncomputable section

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U B : Set (E n)} {f : E n → V} {C : ℝ}

variable {I : Type} [MetricSpace I] [CompactSpace I] {W : Set (I × E n)}
  {X : I → E n → V} {ε : ℝ}

def good (W : Set (I × E n)) (X : I → E n → V) (ε M : ℝ) : Set I :=
  {i | ∃ g : E n → V, ContDiff ℝ ∞ g ∧ tsupport g ⊆ {y | (i,y) ∈ W} ∧
    (∀ y, ‖fderiv ℝ g y‖ ≤ M) ∧ Integrable (error (X i) g) ∧ cost (X i) g < ε}

omit [CompactSpace I] in
theorem good_mono (W : Set (I × E n)) (X : I → E n → V) (ε : ℝ) :
    Monotone (fun M => interior (good W X ε M)) := by
  intro M N h
  apply interior_mono
  rintro i ⟨g,hg,hs,hd,h₁,h₂⟩
  exact ⟨g,hg,hs,fun y => (hd y).trans h,h₁,h₂⟩

omit [CompactSpace I] in
theorem good_local (hB : IsCompact B) (ho : IsOpen W) (hb : ∀ i, Bound B C (X i))
    (ht : ∀ i, ∀ᵐ y ∂volume, ContinuousAt (fun j => X j y) i) (i : I)
    {U : Set (E n)} (hu : IsOpen U) (huB : U ⊆ B) (huW : U ⊆ {y | (i,y) ∈ W})
    (hc : ContinuousOn (X i) U) (ha : ∀ᵐ y ∂volume, X i y ≠ 0 → y ∈ U) (hε : 0 < ε) :
    ∃ M, i ∈ interior (good W X ε M) := by
  obtain ⟨g,hg,hs,hb',hl⟩ := local_test hB (hb i) hu huB hc ha hε
  obtain ⟨M,hM⟩ := hB.exists_bound_of_continuousOn (hg.continuous_fderiv (by simp)).continuousOn
  have hd (y : E n) : ‖fderiv ℝ g y‖ ≤ max M 0 := by
    by_cases hy : y ∈ B
    · exact (hM _ hy).trans (le_max_left _ _)
    rw [show fderiv ℝ g y = 0 from image_eq_zero_of_notMem_tsupport
      (fun he => hy (huB (hs (tsupport_fderiv_subset ℝ he)))),norm_zero]
    exact le_max_right _ _
  have hs' : IsCompact (tsupport g) :=
    hB.of_isClosed_subset (isClosed_tsupport _) (hs.trans huB)
  have hp : ({i} : Set I) ×ˢ tsupport g ⊆ W := by
    rintro ⟨j,y⟩ ⟨hj,hy⟩
    obtain rfl : j = i := hj
    exact huW (hs hy)
  obtain ⟨P,Q,hP,_,hi,hQ,hPQ⟩ := generalized_tube_lemma isCompact_singleton hs' ho hp
  have he := tendsto_cost (l:=𝓝 i) (φ:=X) (ψ:=fun _ => g) (g:=g) (f:=X i)
    hB hb (fun _ => hb') (ht i) (Eventually.of_forall fun _ => tendsto_const_nhds)
  refine ⟨max M 0,mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [hP.mem_nhds (hi (mem_singleton i)),he.eventually (gt_mem_nhds hl)] with j hj hj'
  exact ⟨g,hg,fun _ hy => hPQ (show (j,_) ∈ P ×ˢ Q from ⟨hj,hQ hy⟩),
    hd,error_integrable hB (hb j) hb',hj'⟩

theorem good_uniform (W : Set (I × E n)) (X : I → E n → V) (ε : ℝ)
    (h : ∀ i, ∃ M, i ∈ interior (good W X ε M)) :
    ∃ M, 0 < M ∧ ∀ i, i ∈ good W X ε M := by
  have hm := good_mono W X ε
  obtain ⟨M,hM⟩ := isCompact_univ.elim_directed_cover (fun M => interior (good W X ε M))
    (fun _ => isOpen_interior) (fun i _ => mem_iUnion.mpr (h i)) hm.directed_le
  exact ⟨max M 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun i => interior_subset (hm (le_max_left _ _) (hM (mem_univ i)))⟩

end
end Dar.Gibbs.Test
