module

public import Dar.ProjectedPair
public import Dar.SectionCoincidence

@[expose] public section

/-!
# Common coordinates for parallel faces

Orthogonal projection onto the orthogonal complement of the exposing
normal preserves distances on each supporting hyperplane. Thus a single
linear map computes the volumes of both faces and of their sum.
-/

open MeasureTheory Metric Set ConvexBody Module
open scoped Pointwise RealInnerProductSpace

namespace Dar
open Competitor

variable {j : ℕ}

private theorem compact_face (X : ConvexBody (E (j + 1))) (v : U (j + 1)) :
    IsCompact (exposed X v) :=
  X.isCompact.inter_right (isClosed_eq (continuous_id.inner continuous_const) continuous_const)

private noncomputable def asBody (X : ConvexBody (E (j + 1))) (v : U (j + 1)) :
    ConvexBody (E (j + 1)) :=
  ⟨exposed X v, Boundary.Face.convex_exposed X v, compact_face X v, by
    obtain ⟨x, hx, he⟩ := X.exists_mem_inner_eq_innerSupportFun v.val
    exact ⟨x, hx, he⟩⟩

private theorem face_projVol (X : ConvexBody (E (j + 1))) (v : U (j + 1))
    (hv : ‖v.val‖ = 1) :
    (asBody X v).projVol (orthHyperplaneProj hv) = μHE[j].real (exposed X v) := by
  let P : projectionGrassmannian (E (j + 1)) j := orthHyperplaneProj hv
  let V := LinearMap.range P.val.toLinearMap
  let S := exposed X v
  let g : S → V := fun x => ⟨P.val x.val, x.val, rfl⟩
  have hd : finrank ℝ V = j := finrank_range_of_mem_projectionGrassmannian P.property
  have hg : Isometry g := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (P.val x.val) (P.val y.val) = dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    have he : P.val (x.val - y.val) = x.val - y.val := by
      apply Submodule.starProjection_eq_self_iff.mpr
      apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      rw [inner_sub_left, x.property.2, y.property.2, sub_self]
    rw [he]
  have him : g '' univ = (Subtype.val ⁻¹' (P.val '' S) : Set V) := by
    ext y
    constructor
    · rintro ⟨x, _, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨⟨x, hx⟩, mem_univ _, Subtype.ext he⟩
  rw [projVol_def]
  change volume.real (Subtype.val ⁻¹' (P.val '' S) : Set V) = μHE[j].real S
  rw [← him, measureReal_def, measureReal_def,
    ← InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hd,
    hg.euclideanHausdorffMeasure_image, ← isometry_subtype_coe.euclideanHausdorffMeasure_image,
    Subtype.coe_image_univ]

/-- Identify the two facets with a pair of full-dimensional bodies in common
coordinates. The volume identity holds for every supporting face with the
same normal, including those of lower dimension. -/
theorem facet_coordinates (K L : ConvexBody (E (j + 1))) (v : U (j + 1))
    (hK : 0 < μHE[j].real (exposed K v)) (hL : 0 < μHE[j].real (exposed L v)) :
    ∃ (Q : Bodies j) (F : E (j + 1) →L[ℝ] Space j),
      Q.K = F '' exposed K v ∧ Q.L = F '' exposed L v ∧
      volume.real Q.K = μHE[j].real (exposed K v) ∧
      volume.real Q.L = μHE[j].real (exposed L v) ∧
      volume.real (Q.K + Q.L) = μHE[j].real (exposed (K + L) v) ∧
      (∀ X : ConvexBody (E (j + 1)), volume.real (F '' exposed X v) = μHE[j].real (exposed X v)) ∧
      F v.val = 0 := by
  have hv := mem_sphere_zero_iff_norm.mp v.property
  obtain ⟨F, hz, hm⟩ := projection_coordinates (j := j) (orthHyperplaneProj hv)
  have measure (X : ConvexBody (E (j + 1))) :
      volume.real (F '' exposed X v) = μHE[j].real (exposed X v) :=
    (hm (asBody X v)).trans (face_projVol X v hv)
  have hc (X : ConvexBody (E (j + 1))) : Convex ℝ (F '' exposed X v) :=
    (Boundary.Face.convex_exposed X v).linear_image F.toLinearMap
  have hi (X : ConvexBody (E (j + 1))) (hx : 0 < μHE[j].real (exposed X v)) :
      (interior (F '' exposed X v)).Nonempty := by
    rw [← measure X] at hx
    apply Set.nonempty_iff_ne_empty.mpr
    intro he
    have hn : volume (F '' exposed X v) = 0 :=
      (hc X).addHaar_eq_zero_iff_interior_eq_empty.mpr he
    exact hx.ne' (by simp [Measure.real, hn])
  let Q := Bodies.ofSets (F '' exposed K v) (F '' exposed L v)
    ((compact_face K v).image F.continuous) ((compact_face L v).image F.continuous)
    (hc K) (hc L) (hi K hK) (hi L hL)
  refine ⟨Q, F, rfl, rfl, measure K, measure L, ?_, measure,
    (hz v.val).mpr (orthHyperplaneProj_apply_self hv)⟩
  have hsum := measure (K + L)
  rw [Boundary.Chart.exposed_add, Set.image_add] at hsum
  rw [Boundary.Chart.exposed_add]
  exact hsum

end Dar
