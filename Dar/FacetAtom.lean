module

public import Dar.RollingNormal
public import Dar.BoundaryShift
public import Dar.CapCluster
public import Dar.Model

@[expose] public section

/-!
# The mass of a normal direction

The preimage of a singleton under the Gauss map agrees with the
corresponding exposed face up to boundary area zero. Consequently
the singleton test in the induction can be read in terms of the
Hausdorff measures of the parallel faces.
-/

open Set MeasureTheory Convex ConvexBody
open scoped Pointwise

namespace Dar
open Competitor Boundary

variable {n j : ℕ}

/-- The atom of the surface area measure is the area of the entire
exposed face, including its points with more than one outer normal. -/
theorem facet_atom {K : ConvexBody (E n)} (hn : 2 ≤ n)
    (hi : (interior (K : Set (E n))).Nonempty) (v : U n) :
    (areaMeasure (n-1) K).real {v} = μHE[n-1].real (exposed K v) := by
  let : NeZero n := ⟨by omega⟩
  have hf (x : E n) : x ∈ exposed K v ↔ K.IsOuterNormal x v.val := mem_bundle_iff
  have hs : exposed K v ⊆ frontier (K : Set (E n)) :=
    fun x hx => ((hf x).mp hx).mem_frontier
  have he : (normal K ⁻¹' {v}) =ᵐ[surf K] exposed K v := by
    filter_upwards [ae_frontier K,ae_unique hn hi] with x hx hu
    have hu' := normal_spec hi hx
    change normal K x = v ↔ x ∈ exposed K v
    rw [hf]
    exact ⟨fun h => h ▸ hu',fun h => hu.unique hu' h⟩
  rw [← area_map hn hi,measureReal_def,
    Measure.map_apply_of_aemeasurable (ae_normal hn hi) (measurableSet_singleton v),
    measure_congr he,surf,Measure.restrict_apply' isClosed_frontier.measurableSet,
    inter_eq_self_of_subset_left hs,measureReal_def]

/-- The same formula in the normalization of the variational identity. -/
theorem facet_atom_origin {K : ConvexBody (E n)} (hn : 2 ≤ n)
    (hi : (0:E n) ∈ interior (K : Set (E n))) (v : U n) :
    (area K).real {v} = μHE[n-1].real (exposed K v) := by
  rw [area,lpSurfaceAreaMeasure_one_eq_areaMeasure (by omega) K hi]
  exact facet_atom hn ⟨0,hi⟩ v

/-- The geometric form of the singleton test. -/
theorem facet_pair (hj : 1 ≤ j) {P : Bodies (j+1)} {Q : Bodies j}
    {K L C : ConvexBody (E (j+1))} (pos : Position P K L C) (v : U (j+1))
    (hk : volume.real Q.K = μHE[j].real (exposed K v))
    (hl : volume.real Q.L = μHE[j].real (exposed L v))
    (hs : Q.volumes.sumVol = μHE[j].real (exposed (K+L) v)) :
    AreaPair j P Q (μHE[j].real (exposed C v)) := by
  have hn : 2 ≤ j+1 := by omega
  have hi := pos.inside
  rw [pos.inter,interior_inter] at hi
  have hu : (0:E (j+1)) ∈ interior (↑(K+L) : Set (E (j+1))) := by
    refine interior_mono ?_ hi.1
    exact fun x hx => ⟨x,hx,0,interior_subset hi.2,add_zero x⟩
  exact (facet_atom_origin hn pos.inside v) ▸ atom_pair pos v
    (hk.trans (facet_atom_origin hn hi.1 v).symm)
    (hl.trans (facet_atom_origin hn hi.2 v).symm)
    (hs.trans (facet_atom_origin hn hu v).symm)

end Dar
