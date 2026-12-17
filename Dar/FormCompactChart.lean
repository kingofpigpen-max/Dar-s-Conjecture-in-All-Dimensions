module

public import Dar.FormFlatBoundary

@[expose] public section

/-!
# Restoring forms in a straightened chart

Extend the restored field by zero off the chart. Compact support
strictly inside the target guarantees smoothness across the sides
of the chart, including where they meet the boundary.
-/

open Module Set Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace Dar.Forms.Halfspace.FlatChart

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e x : E} {k : ℕ} {f : E → ℝ} {N : E → E}
  (D : FlatChart e f N) (α : E → Form E k)

def insertForm : E → Form E k := D.source.indicator (D.restore α)

theorem insertForm_near (hx : x ∈ D.source) :
    D.insertForm α =ᶠ[𝓝 x] D.restore α := by
  filter_upwards [D.open_source.mem_nhds hx] with y hy
  exact indicator_of_mem hy _

theorem support_insertForm : Function.support (D.insertForm α) ⊆
    D.symm '' (D.target ∩ tsupport α) := by
  intro z hz
  by_cases hm : z ∈ D.source
  · refine ⟨D.toOpenPartialHomeomorph z,⟨D.map_source hm,?_⟩,D.left_inv hm⟩
    by_contra hn
    apply hz
    rw [(D.insertForm_near α hm).self_of_nhds,restore,image_eq_zero_of_notMem_tsupport hn]
    rfl
  · exact False.elim (hz (indicator_of_notMem hm _))

variable {α} (hc : HasCompactSupport α) (hs : tsupport α ⊆ D.target)

include hc hs in
theorem tsupport_insertForm : tsupport (D.insertForm α) ⊆ D.symm '' tsupport α :=
  closure_minimal ((D.support_insertForm α).trans
    (image_mono inter_subset_right))
    (hc.image_of_continuousOn (D.continuousOn_symm.mono hs)).isClosed

include hc hs in
theorem compact_insertForm : HasCompactSupport (D.insertForm α) :=
  (hc.image_of_continuousOn (D.continuousOn_symm.mono hs)).of_isClosed_subset
    (isClosed_tsupport _) (D.tsupport_insertForm hc hs)

include hc hs in
theorem zero_insertForm (hx : x ∉ D.source) :
    D.insertForm α =ᶠ[𝓝 x] fun _ => 0 := by
  have hn : x ∉ tsupport (D.insertForm α) := by
    intro h
    obtain ⟨y,hy,rfl⟩ := D.tsupport_insertForm hc hs h
    exact hx (D.map_target (hs hy))
  filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hn] with z hz
  exact image_eq_zero_of_notMem_tsupport hz

include hc hs in
theorem smooth_insertForm (hα : ContDiff ℝ ∞ α) : ContDiff ℝ ∞ (D.insertForm α) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hm : z ∈ D.source
  · exact (D.restore_smooth hα hm).congr_of_eventuallyEq (D.insertForm_near _ hm)
  · exact contDiffAt_const.congr_of_eventuallyEq (D.zero_insertForm hc hs hm)

theorem absolute_insertForm {α : E → Form E (k+1)}
    (hα : ContDiff ℝ ∞ α) (hi : pull (reflectionMap e) α = α)
    (hx : x ∈ D.source) (hz : f x = 0) :
    (D.insertForm α x).curryLeft (N x) = 0 ∧
      (extDeriv (D.insertForm α) x).curryLeft (N x) = 0 := by
  have h := D.insertForm_near α hx
  rw [h.self_of_nhds,h.extDeriv_eq]
  exact D.absolute hα hi hx hz

end

end Dar.Forms.Halfspace.FlatChart
