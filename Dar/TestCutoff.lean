module

public import Dar.Competitor
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Topology.Compactness.SigmaCompact

@[expose] public section

/-!
# Smooth tests inside an open set

On an increasing family of compact subsets, cut off the original
field and use a support-preserving smooth approximation. Outside
the open set all approximants vanish identically.
-/

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Dar.Gibbs.Test
open Competitor

noncomputable section

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U B : Set (E n)} {f : E n → V} {C : ℝ}

theorem compact_cutoff (ho : IsOpen U) (hf : ContinuousOn f U)
    (hc : ∀ x, ‖f x‖ ≤ C) {K : Set (E n)} (hK : IsCompact K) (hu : K ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E n → V, ContDiff ℝ ∞ g ∧ tsupport g ⊆ U ∧
      (∀ x, ‖g x‖ ≤ ε+C) ∧ ∀ x ∈ K, dist (g x) (f x) < ε := by
  obtain ⟨L,hL,h₁,h₂⟩ := exists_compact_between hK ho hu
  obtain ⟨φ,h₀,h₃,hφ⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.mpr h₁)
  let F := L.indicator (fun x => φ x • f x)
  have hF : Continuous F := by
    apply continuous_indicator
    · intro x hx
      rw [show φ x = 0 from h₀ hx.2,zero_smul]
    · rw [hL.isClosed.closure_eq]
      exact φ.continuous.continuousOn.smul (hf.mono h₂)
  obtain ⟨g,hg,hg',hs⟩ := hF.exists_contDiff_approx ⊤
    (continuous_const (y:=ε)) (fun _ => hε)
  refine ⟨g,hg,(closure_minimal (hs.trans support_indicator_subset) hL.isClosed).trans h₂,?_,?_⟩
  · intro x
    have hh : ‖F x‖ ≤ C := by
      by_cases hx : x ∈ L
      · rw [show F x = _ from indicator_of_mem hx (fun z => φ z • f z),norm_smul,
          Real.norm_of_nonneg (hφ x).1]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hφ x).2).trans (hc x)
      · rw [show F x = 0 from indicator_of_notMem hx _,norm_zero]
        exact (norm_nonneg _).trans (hc x)
    have hd := hg' x
    rw [dist_eq_norm] at hd
    exact (norm_le_norm_sub_add _ _).trans (add_le_add hd.le hh)
  · intro x hx
    have he : F x = f x := by
      rw [show F x = _ from indicator_of_mem (interior_subset (h₁ hx)) (fun z => φ z • f z),
        show φ x = 1 from h₃ hx,one_smul]
    exact he ▸ hg' x

theorem smooth_sequence (ho : IsOpen U) (hf : ContinuousOn f U)
    (hc : ∀ x, ‖f x‖ ≤ C) :
    ∃ g : ℕ → E n → V, (∀ i, ContDiff ℝ ∞ (g i)) ∧ (∀ i, tsupport (g i) ⊆ U) ∧
      (∀ i x, ‖g i x‖ ≤ 1+C) ∧
      ∀ x, x ∈ U → Tendsto (fun i => g i x) atTop (𝓝 (f x)) := by
  let := ho.locallyCompactSpace
  let K (i) := (Subtype.val : U → E n) '' compactCovering U i
  have hk (i) : IsCompact (K i) := (isCompact_compactCovering U i).image continuous_subtype_val
  have hu (i) : K i ⊆ U := image_subset_iff.mpr fun x _ => x.property
  choose g hg hs hb he using fun i => compact_cutoff ho hf hc (hk i) (hu i)
    (by positivity : 0 < 1 / ((i:ℝ)+1))
  refine ⟨g,hg,hs,fun i x => (hb i x).trans (add_le_add_left
    (div_le_self zero_le_one (le_add_of_nonneg_left (by positivity))) _),?_⟩
  intro x hx
  obtain ⟨j,hj⟩ := exists_mem_compactCovering (⟨x,hx⟩ : U)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop j,
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually (gt_mem_nhds hε)] with i hi hi'
  exact (he i x ⟨⟨x,hx⟩,compactCovering_subset U hi hj,rfl⟩).trans hi'

end
end Dar.Gibbs.Test
