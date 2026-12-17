module

public import Dar.TestUniform
public import Dar.NormalBounded

@[expose] public section

/-!
# Smooth approximation on a moving shell

The null-level condition is imposed separately for each parameter.
It gives almost everywhere continuity in the parameter at the
two boundaries of the shell.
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

theorem shell_uniform (W : Set (I × E n)) (ho : IsOpen W)
    (ρ : I → E n → ℝ) (hr : Continuous (Function.uncurry ρ))
    (hnull : ∀ i, ∀ᵐ y ∂volume, ρ i y ≠ 1 ∧ ρ i y ≠ 2)
    (ξ : I → E n → V)
    (hc : ContinuousOn (Function.uncurry ξ) {p | ρ p.1 p.2 ∈ Icc (1:ℝ) 2})
    (hs : ∀ i y, ρ i y ∈ Icc (1:ℝ) 2 → ξ i y ≠ 0 → (i,y) ∈ W)
    (R : ℝ) (hb : ∀ i y, ρ i y ∈ Icc (1:ℝ) 2 → ‖y‖ ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M, 0 < M ∧ ∀ i, i ∈ good W (fun j => {y | ρ j y ∈ Icc (1:ℝ) 2}.indicator (ξ j)) ε M := by
  let : MeasurableSpace I := borel _
  let : BorelSpace I := ⟨rfl⟩
  let S := {p : I × E n | ρ p.1 p.2 ∈ Icc (1:ℝ) 2}
  let B : Set (E n) := closedBall 0 R
  let X := fun i => {y | ρ i y ∈ Icc (1:ℝ) 2}.indicator (ξ i)
  have yes {i y} (hy : ρ i y ∈ Icc (1:ℝ) 2) : X i y = ξ i y :=
    indicator_of_mem (show y ∈ {y | ρ i y ∈ Icc (1:ℝ) 2} from hy) _
  have no {i y} (hy : ρ i y ∉ Icc (1:ℝ) 2) : X i y = 0 :=
    indicator_of_notMem (show y ∉ {y | ρ i y ∈ Icc (1:ℝ) 2} from hy) _
  have hB : IsCompact B := isCompact_closedBall _ _
  have hS : IsCompact S := (isCompact_univ.prod hB).of_isClosed_subset
    (isClosed_Icc.preimage hr) (fun p hp => ⟨mem_univ _,mem_closedBall_zero_iff.mpr (hb _ _ hp)⟩)
  have hsm : StronglyMeasurable (S.indicator (Function.uncurry ξ)) :=
    Over.indicator_measurable hS.measurableSet
      (continuousOn_iff_continuous_domRestrict.mp hc).stronglyMeasurable
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn hc
  have hx (i) : Bound B (max C 0) (X i) := by
    refine ⟨?_,?_,?_⟩
    · exact hsm.comp_measurable ((measurable_const (a:=i)).prodMk measurable_id)
    · intro y
      by_cases hy : ρ i y ∈ Icc (1:ℝ) 2
      · exact (show ‖X i y‖ = ‖ξ i y‖ from congrArg norm (yes hy)).le.trans
          ((hC (i,y) hy).trans (le_max_left _ _))
      · rw [no hy,norm_zero]
        exact le_max_right _ _
    · intro y hy
      exact no (fun h => hy (mem_closedBall_zero_iff.mpr (hb i y h)))
  have hρ (i) : Continuous (ρ i) := hr.comp (continuous_const.prodMk continuous_id)
  have ht (i) : ∀ᵐ y ∂volume, ContinuousAt (fun j => X j y) i := by
    filter_upwards [hnull i] with y hy
    have hr' : Continuous (fun j => ρ j y) := hr.comp (continuous_id.prodMk continuous_const)
    by_cases hz : ρ i y ∈ Icc (1:ℝ) 2
    · have hi : S ∈ 𝓝 (i,y) := by
        apply mem_of_superset ((hr.continuousAt (x:=(i,y))).preimage_mem_nhds (Ioo_mem_nhds
          (lt_of_le_of_ne hz.1 (Ne.symm hy.1)) (lt_of_le_of_ne hz.2 hy.2)))
        exact preimage_mono Ioo_subset_Icc_self
      have ha : ContinuousAt (fun j => ξ j y) i :=
        ((hc (i,y) hz).continuousAt hi).comp (f:=fun j => (j,y)) (continuousAt_id.prodMk continuousAt_const)
      apply ha.congr_of_eventuallyEq
      filter_upwards [(continuousAt_id.prodMk (continuousAt_const (y:=y))).preimage_mem_nhds hi]
        with j hj using yes (i:=j) (y:=y) hj
    · apply (continuousAt_const (y:=(0:V))).congr_of_eventuallyEq
      filter_upwards [hr'.continuousAt.eventually (isClosed_Icc.isOpen_compl.eventually_mem hz)]
        with j hj using no hj
  apply good_uniform
  intro i
  let U := {y | (i,y) ∈ W} ∩ ρ i ⁻¹' Ioo (1:ℝ) 2
  have hu : IsOpen U :=
    (ho.preimage (continuous_const.prodMk continuous_id)).inter (isOpen_Ioo.preimage (hρ i))
  have hv : MapsTo (fun y => (i,y)) U S := fun _ h => Ioo_subset_Icc_self h.2
  have huB : U ⊆ B := fun y hy => mem_closedBall_zero_iff.mpr (hb i y (hv hy))
  have hv' : ContinuousOn (ξ i) U :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn hv
  refine good_local hB ho hx ht i hu huB inter_subset_left
    (hv'.congr (fun y hy => yes (i:=i) (y:=y) (hv hy))) ?_ hε
  filter_upwards [hnull i] with y hy
  intro hxy
  have hi : ρ i y ∈ Icc (1:ℝ) 2 := by
    by_contra h
    exact hxy (no h)
  have he : X i y = ξ i y := yes hi
  exact ⟨hs i y hi (he ▸ hxy),lt_of_le_of_ne hi.1 (Ne.symm hy.1),lt_of_le_of_ne hi.2 hy.2⟩

end
end Dar.Gibbs.Test
