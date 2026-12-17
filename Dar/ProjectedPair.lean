module

public import Dar.Attainment
public import Dar.Projection
public import TauCeti.Analysis.Convex.Measure

@[expose] public section

/-!
# A lower-dimensional pair from orthogonal projection

Choose orthonormal coordinates in the range of the projection. The
coordinates are the same for the two summands, their Minkowski sum
and their intersection. Projection can enlarge the intersection, so
the projected intersection gives a lower bound for the new maximum.
-/

open MeasureTheory Module Set ConvexBody
open scoped Pointwise

namespace Dar

local notation "E" n:max => EuclideanSpace ℝ (Fin n)

variable {n j : ℕ}

/-- Represent a projection in product coordinates while retaining the
Euclidean volume in its range. -/
theorem projection_coordinates (P : projectionGrassmannian (E n) j) :
    ∃ F : E n →L[ℝ] Space j, (∀ y, F y = 0 ↔ P.val y = 0) ∧
      ∀ B : ConvexBody (E n), volume.real (F '' (B : Set (E n))) = B.projVol P := by
  let V := LinearMap.range P.val.toLinearMap
  let p : E n →L[ℝ] V := P.val.codRestrict V fun x => ⟨x, rfl⟩
  have hr : finrank ℝ V = j := finrank_range_of_mem_projectionGrassmannian P.property
  let a : V ≃ₗᵢ[ℝ] E j := ((stdOrthonormalBasis ℝ V).reindex (finCongr hr)).repr
  let e : V ≃L[ℝ] Space j := a.toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin j => ℝ))
  have hp : MeasurePreserving e volume volume :=
    (PiLp.volume_preserving_ofLp (Fin j)).comp a.measurePreserving
  refine ⟨e.toContinuousLinearMap.comp p, fun y => ?_, fun B => ?_⟩
  · change e (p y) = 0 ↔ P.val y = 0
    rw [map_eq_zero_iff e e.injective]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  · have hm := hp.measure_preimage_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (e '' (p '' (B : Set (E n))))
    rw [Set.preimage_image_eq _ e.injective] at hm
    have hi : p '' (B : Set (E n)) = (Subtype.val ⁻¹' (P.val '' (B : Set (E n))) : Set V) := by
      ext y
      exact ⟨fun ⟨x, hx, he⟩ => ⟨x, hx, congrArg Subtype.val he⟩,
        fun ⟨x, hx, he⟩ => ⟨x, hx, Subtype.ext he⟩⟩
    rw [projVol_def, ← hi]
    rw [image_image] at hm
    exact congrArg ENNReal.toReal hm.symm

/-- Construct the projected pair for the induction step. -/
theorem exists_projected_pair (K L C : ConvexBody (E (j + 1)))
    (h0 : (0 : E (j + 1)) ∈ interior (C : Set (E (j + 1))))
    (hi : (C : Set (E (j + 1))) = (K : Set (E (j + 1))) ∩ (L : Set (E (j + 1))))
    (x : E (j + 1)) (hx : ‖x‖ = 1) :
    ∃ Q : Bodies j, volume.real Q.K = K.projVol (orthHyperplaneProj hx) ∧
      volume.real Q.L = L.projVol (orthHyperplaneProj hx) ∧
      volume.real (Q.K + Q.L) = (K + L).projVol (orthHyperplaneProj hx) ∧
      C.projVol (orthHyperplaneProj hx) ≤ Q.M ∧
      ∃ F : E (j + 1) →L[ℝ] Space j, F x = 0 ∧
        Q.K = F '' (K : Set (E (j + 1))) ∧ Q.L = F '' (L : Set (E (j + 1))) := by
  let P := orthHyperplaneProj hx
  obtain ⟨F, hz, hv⟩ := projection_coordinates P
  have hK : (C : Set (E (j + 1))) ⊆ K := hi.subset.trans inter_subset_left
  have hL : (C : Set (E (j + 1))) ⊆ L := hi.subset.trans inter_subset_right
  have hC : (interior (F '' (C : Set (E (j + 1))))).Nonempty := by
    have hpos : 0 < volume.real (F '' (C : Set (E (j + 1)))) :=
      (hv C).symm ▸ projVol_pos_of_nonempty_interior (K := C) ⟨0, h0⟩ P
    apply Set.nonempty_iff_ne_empty.mpr
    intro hempty
    have hzero : volume (F '' (C : Set (E (j + 1)))) = 0 :=
      (C.convex.linear_image F.toLinearMap).addHaar_eq_zero_iff_interior_eq_empty.mpr hempty
    exact hpos.ne' (by simp [Measure.real, hzero])
  let Q := Bodies.ofSets (F '' (K : Set (E (j + 1)))) (F '' (L : Set (E (j + 1))))
    (K.isCompact.image F.continuous) (L.isCompact.image F.continuous)
    (K.convex.linear_image F.toLinearMap) (L.convex.linear_image F.toLinearMap)
    (hC.mono (interior_mono (image_mono hK))) (hC.mono (interior_mono (image_mono hL)))
  refine ⟨Q, hv K, hv L, ?_, ?_, F, (hz x).mpr (orthHyperplaneProj_apply_self hx), rfl, rfl⟩
  · have hs := hv (K + L)
    rw [ConvexBody.coe_add, Set.image_add] at hs
    exact hs
  · have hmax : volume.real (Q.K ∩ shift 0 Q.L) ≤ Q.M := Q.maximum.2 ⟨0, rfl⟩
    have hshift : shift 0 Q.L = Q.L := by simp [shift]
    rw [hshift] at hmax
    rw [← hv C]
    exact (measureReal_mono (subset_inter (image_mono hK) (image_mono hL))
      (Q.compactK.inter Q.compactL).measure_lt_top.ne).trans hmax

end Dar
