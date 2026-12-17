module

public import Dar.WidthRigidity
public import Dar.Hemisphere
public import Dar.CapLimit

@[expose] public section

/-!
# Common supporting faces of a selected pair

On a hemisphere transverse to the contact span, take zeros of the cap
moment for fractions tending to zero. The selected pair retains each of
its three images in every such cap. Consequently the limiting faces
meet every fiber, and their common normal lies off the equator.
-/

open MeasureTheory Set Filter Topology ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar
open Competitor Cut

variable {n r : ℕ} {K L C : ConvexBody (E n)} {P : Bodies n} {w : ℝ}
variable {μ ν : Measure (U n)} {T : E n →L[ℝ] E r}

/-- The face with normal u meets every fiber of T that meets X. -/
def Saturated (T : E n →L[ℝ] E r) (X : ConvexBody (E n)) (u : U n) : Prop :=
  ∀ x ∈ X, ∃ y ∈ X, T y = T x ∧ ⟪y,u.val⟫ = h X u

/-- Each unit vector in the kernel is the direction of the kernel
component of a common normal to three faces meeting all fibers. -/
theorem Selection.Selected.faces (sel : Selection.Selected w P K L C T) (hn : 2 ≤ n)
    (hw : 1/2 < w) (hw' : w < 1) (hd : (model.data w).D n < 1)
    (hc : Contacts K L C μ ν)
    (hs : Submodule.span ℝ (Subtype.val '' μ.support) = (LinearMap.ker T.toLinearMap)ᗮ)
    (hr : 2 ≤ Module.finrank ℝ (LinearMap.ker T.toLinearMap)ᗮ)
    (e : E n) (he : e ∈ LinearMap.ker T.toLinearMap) (he' : ‖e‖ = 1) :
    ∃ u : U n, ∃ t : ℝ, 0 < t ∧ u.val - t • e ∈ (LinearMap.ker T.toLinearMap)ᗮ ∧
      Saturated T K u ∧ Saturated T L u ∧ Saturated T C u := by
  let S := (LinearMap.ker T.toLinearMap)ᗮ
  let : Nontrivial S := Module.finrank_pos_iff.mp
    (show 0 < Module.finrank ℝ S from lt_of_lt_of_le (by decide : 0 < 2) hr)
  have := hc.finite
  have hC : (interior (C : Set (E n))).Nonempty := ⟨0,sel.position.inside⟩
  have hμ : μ ≤ areaMeasure (n-1) C := by
    rw [← Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure (by omega : 1 ≤ n) C hc.inside]
    exact (Measure.le_add_right le_rfl).trans_eq hc.split.symm
  have heS : e ∈ Sᗮ := by
    unfold S
    rw [Submodule.orthogonal_orthogonal]
    exact he
  let p (i : ℕ) : Ioo (0 : ℝ) 1 :=
    ⟨1 / (((i+1 : ℕ) : ℝ) + 1), by
      constructor
      · positivity
      · rw [div_lt_one (by positivity)]
        exact lt_add_of_pos_left _ (by positivity)⟩
  have hp : Tendsto (fun i => (p i).val) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  choose v hv ht using fun i => hemisphere_zero hC hμ hs (sel.nonzero hn hw hw' hd hc)
    hc.symm.balance e heS he' (p i)
  choose t htr hts using ht
  have him (i : ℕ) := sel.images hn hw hw' hd hc (v i) (p i) (hv i)
  let a (i : ℕ) : Icc (0 : ℝ) 1 := ⟨t i,htr i⟩
  obtain ⟨⟨u,c⟩,φ,hφ,hlim⟩ := CompactSpace.tendsto_subseq (fun i => (v i,a i))
  rw [nhds_prod_eq] at hlim
  have hu : Tendsto (v ∘ φ) atTop (𝓝 u) := hlim.fst
  have htc : Tendsto (t ∘ φ) atTop (𝓝 c.val) :=
    (continuous_subtype_val.tendsto c).comp hlim.snd
  have hpc : Tendsto (fun i => ((p ∘ φ) i).val) atTop (𝓝 0) := hp.comp hφ.tendsto_atTop
  have huS : u.val - c.val • e ∈ S := by
    have hdif := ((continuous_subtype_val.tendsto u).comp hu).sub
      (htc.smul (tendsto_const_nhds (x := e)))
    exact S.isClosed_of_finiteDimensional.mem_of_tendsto hdif
      (Eventually.of_forall fun i => hts (φ i))
  have hne := cap_not_orthogonal hC T hu hpc (fun i => (him (φ i)).2.2)
  have hpos : 0 < c.val := lt_of_le_of_ne c.property.1 fun hc0 =>
    hne (by simpa only [← hc0, zero_smul, sub_zero, S] using huS)
  exact ⟨u,c.val,hpos,huS,
    cap_saturation sel.position.left_nonempty T hu hpc (fun i => (him (φ i)).1),
    cap_saturation sel.position.right_nonempty T hu hpc (fun i => (him (φ i)).2.1),
    cap_saturation hC T hu hpc (fun i => (him (φ i)).2.2)⟩

end Dar
