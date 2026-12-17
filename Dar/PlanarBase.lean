module

public import Dar.PlanarGeometry
public import PaperLib.Geometry.Convex.MixedVolume.Bonnesen
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-!
# The mixed-area inputs for the planar case

PaperLib works with Euclidean convex bodies. The map `WithLp.toLp 2`
preserves Lebesgue area and carries translates and Minkowski combinations
to the corresponding Euclidean sets. In particular the extremal Euclidean
dilates give admissible translates for the radii in `Dar.Bodies`.
-/

open MeasureTheory Set
open scoped Pointwise

namespace Dar.Bodies

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def toPlane : Space 2 ≃L[ℝ] Plane :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm

private noncomputable def planarBody (X : Set (Space 2)) (hc : Convex ℝ X)
    (hk : IsCompact X) (hi : (interior X).Nonempty) : ConvexBody Plane where
  carrier := toPlane '' X
  convex' := hc.linear_image toPlane.toLinearEquiv.toLinearMap
  isCompact' := hk.image toPlane.continuous
  nonempty' := (hi.mono interior_subset).image _

private theorem interior_toPlane {X : Set (Space 2)} (hi : (interior X).Nonempty) :
    (interior (toPlane '' X)).Nonempty := by
  change (interior (toPlane.toHomeomorph '' X)).Nonempty
  rw [← toPlane.toHomeomorph.image_interior]
  exact hi.image _

private theorem area_toPlane (X : Set (Space 2)) :
    volume.real (toPlane '' X) = volume.real X := by
  have hp : MeasurePreserving toPlane volume volume := PiLp.volume_preserving_toLp (Fin 2)
  have hm := hp.measure_preimage_emb toPlane.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (toPlane '' X)
  rw [Set.preimage_image_eq _ toPlane.injective] at hm
  exact congrArg ENNReal.toReal hm.symm

private theorem smul_toPlane (X : Set (Space 2)) (t : ℝ) :
    toPlane '' (t • X) = t • (toPlane '' X) :=
  Set.image_smul_comm toPlane t X (map_smul toPlane t)

private theorem shift_toPlane (X : Set (Space 2)) (z : Plane) (t : ℝ) :
    toPlane '' shift (toPlane.symm z) (t • X) = z +ᵥ (t • (toPlane '' X)) := by
  rw [← smul_toPlane]
  change toPlane '' ((toPlane.symm z + ·) '' (t • X)) = (z + ·) '' (toPlane '' (t • X))
  rw [Set.image_image, Set.image_image]
  simp only [map_add, ContinuousLinearEquiv.apply_symm_apply]

private theorem planar_inputs (P : Bodies 2) : P.AreaPolynomial ∧ P.RelativeBonnesen := by
  let K := planarBody P.K P.convexK P.compactK P.intK
  let L := planarBody P.L P.convexL P.compactL P.intL
  have hK : (interior (K : Set Plane)).Nonempty := interior_toPlane P.intK
  have hL : (interior (L : Set Plane)).Nonempty := interior_toPlane P.intL
  have hk : volume.real (K : Set Plane) = volume.real P.K := area_toPlane P.K
  have hl : volume.real (L : Set Plane) = volume.real P.L := area_toPlane P.L
  have hsum (t : ℝ) : volume.real ((K + t • L : ConvexBody Plane) : Set Plane) =
      volume.real (P.K + t • P.L) := by
    rw [ConvexBody.coe_add, ConvexBody.coe_smul]
    change volume.real (toPlane '' P.K + t • (toPlane '' P.L)) = _
    rw [← smul_toPlane, ← Set.image_add toPlane, area_toPlane]
  have h₁ := ConvexBody.volumeReal_add_smul_fin_two K L zero_le_one
  rw [hsum, hk, hl, one_smul, mul_one, one_pow, one_mul] at h₁
  constructor
  · intro t ht
    have hexp := ConvexBody.volumeReal_add_smul_fin_two K L ht.le
    rw [hsum, hk, hl] at hexp
    rw [hexp, crossArea, h₁]
    ring
  · intro r R hr hR t ht ht'
    have hinner : ConvexBody.relativeInradius K L ≤ r := by
      obtain ⟨z, hz⟩ := ConvexBody.exists_vadd_smul_le_of_relativeInradius hK hL
      refine hr.2 ⟨ConvexBody.relativeInradius_pos hK hL, toPlane.symm z, ?_⟩
      apply (Set.image_subset_image_iff toPlane.injective).mp
      rw [shift_toPlane]
      exact hz
    have houter : R ≤ ConvexBody.relativeOutradius K L := by
      obtain ⟨z, hz⟩ := ConvexBody.exists_le_vadd_smul_of_relativeOutradius hK hL
      refine hR.2 ⟨ConvexBody.relativeOutradius_pos hK hL, toPlane.symm z, ?_⟩
      apply (Set.image_subset_image_iff toPlane.injective).mp
      rw [shift_toPlane]
      exact hz
    have h := ConvexBody.relative_bonnesen_fin_two K L hK hL (hinner.trans ht) (ht'.trans houter)
    rw [hk, hl] at h
    unfold crossArea
    linarith only [h, h₁]

/-- The planar Steiner–Minkowski expansion with the coefficient evaluated at one. -/
theorem areaPolynomial (P : Bodies 2) : P.AreaPolynomial :=
  (planar_inputs P).1

/-- Relative Bonnesen on the interval of extremal translated dilates. -/
theorem relativeBonnesen (P : Bodies 2) : P.RelativeBonnesen :=
  (planar_inputs P).2

/-- Dar's inequality for every pair of planar convex bodies. -/
theorem planar (P : Bodies 2) : P.Bound :=
  P.planar_of_bonnesen P.areaPolynomial P.relativeBonnesen

end Dar.Bodies
