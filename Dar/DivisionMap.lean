module

public import Dar.DivisionVolume
public import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-!
# Height and product coordinates

Splitting off coordinate zero preserves volume. In one direction it lets
us apply the definition of the infimum to two closed strips. In the
other it transfers Brunn–Minkowski to the height coordinate.
-/

open Filter MeasureTheory Set
open scoped Pointwise Topology ENNReal

namespace Dar.Division

variable {j : ℕ} {X Y : Set (ℝ × Space j)} {a b c d : ℝ}

noncomputable def splitHeight (j : ℕ) : Space (j+1) ≃L[ℝ] ℝ × Space j :=
  LinearEquiv.toContinuousLinearEquiv {
    toEquiv := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j+1) => ℝ) 0).toEquiv
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

theorem split_preserves (j : ℕ) : MeasurePreserving (splitHeight j) volume volume :=
  volume_preserving_piFinSuccAbove (fun _ : Fin (j+1) => ℝ) 0

theorem height_volume (X : Set (ℝ × Space j)) :
    volume.real ((splitHeight j).symm '' X) = volume.real X := by
  have he : (splitHeight j).symm '' X = (splitHeight j) ⁻¹' X := by
    ext x
    exact ⟨fun ⟨y, hy, h⟩ => by rw [← h, mem_preimage, ContinuousLinearEquiv.apply_symm_apply]; exact hy,
      fun hx => ⟨_, hx, (splitHeight j).symm_apply_apply x⟩⟩
  rw [he]
  exact congrArg ENNReal.toReal ((split_preserves j).measure_preimage_emb
    (splitHeight j).toHomeomorph.toMeasurableEquiv.measurableEmbedding X)

/-- Form a competitor without imposing any condition on its maximizing
translation. Every maximizing translation gives a translate in height
coordinates with the same overlap. -/
theorem height_pair (hx : IsCompact X) (hy : IsCompact Y)
    (cx : Convex ℝ X) (cy : Convex ℝ Y) (vx : 0 < volume.real X)
    (vy : 0 < volume.real Y) :
    ∃ Q : Bodies (j+1), Q.volumes.prodVol = volume.real X * volume.real Y ∧
      Q.volumes.sumVol = volume.real (X + Y) ∧
      IsGreatest (range fun z => volume.real (X ∩ shift z Y)) Q.M := by
  let e := (splitHeight j).symm
  have hi (U : Set (ℝ × Space j)) (h : (interior U).Nonempty) :
      (interior (e '' U)).Nonempty := by
    change (interior (e.toHomeomorph '' U)).Nonempty
    rw [← e.toHomeomorph.image_interior]
    exact h.image _
  let Q := Bodies.ofSets (e '' X) (e '' Y) (hx.image e.continuous) (hy.image e.continuous)
    (cx.linear_image e.toLinearEquiv.toLinearMap) (cy.linear_image e.toLinearEquiv.toLinearMap)
    (hi X (positive_interior cx vx)) (hi Y (positive_interior cy vy))
  have hz (z : ℝ × Space j) :
      volume.real (Q.K ∩ shift (e z) Q.L) = volume.real (X ∩ shift z Y) := by
    have he : shift (e z) (e '' Y) = e '' shift z Y := by
      simp only [shift, image_image, map_add]
    change volume.real ((e '' X) ∩ shift (e z) (e '' Y)) = _
    rw [he, ← image_inter e.injective]
    exact height_volume _
  refine ⟨Q, congrArg₂ (· * ·) (height_volume X) (height_volume Y), ?_, ?_⟩
  · change volume.real ((e '' X) + (e '' Y)) = _
    rw [← Set.image_add]
    exact height_volume _
  · obtain ⟨v, hv⟩ := Q.maximum.1
    obtain ⟨z, rfl⟩ := e.surjective v
    refine ⟨⟨z, (hz z).symm.trans hv⟩, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact (hz w).symm.le.trans (Q.maximum.2 ⟨e w, rfl⟩)

/-- The volume of a convex combination of compact sets is bounded
below by the smaller volume. -/
theorem min_volume_le (hx : IsCompact X) (hy : IsCompact Y)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v = 1) :
    min (volume.real X) (volume.real Y) ≤ volume.real (u • X + v • Y) := by
  let e := (splitHeight j).symm.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (j + 1) => ℝ)).symm
  have he (S : Set (ℝ × Space j)) : volume.real (e '' S) = volume.real S := by
    let f := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (j + 1) => ℝ)).symm
    have hp : MeasurePreserving f volume volume := PiLp.volume_preserving_toLp _
    have hm := hp.measure_preimage_emb f.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (f '' ((splitHeight j).symm '' S))
    rw [preimage_image_eq _ f.injective, image_image] at hm
    exact (congrArg ENNReal.toReal hm.symm).trans (height_volume S)
  rcases le_or_gt (min (volume.real X) (volume.real Y)) 0 with h | h
  · exact h.trans measureReal_nonneg
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp h
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (j+1))) ≠ 0 := by simp
  have hb := TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le hdim
    ((nonempty_of_measureReal_ne_zero h₁.ne').image e)
    ((nonempty_of_measureReal_ne_zero h₂.ne').image e)
    (hy.image e.continuous).measurableSet.nullMeasurableSet hu hv
    (((hx.image e.continuous).smul u).add ((hy.image e.continuous).smul v)).measure_lt_top.ne
  have hh : e '' (u • X + v • Y) = u • (e '' X) + v • (e '' Y) := by
    rw [Set.image_add, Set.image_smul_comm e u X (map_smul e u),
      Set.image_smul_comm e v Y (map_smul e v)]
  rw [he, he, ← hh, he, finrank_euclideanSpace_fin] at hb
  let p := ((↑(j+1 : ℕ) : ℝ))⁻¹
  have hp : 0 < p := by unfold p; positivity
  apply (Real.rpow_le_rpow_iff h.le measureReal_nonneg hp).mp
  refine le_trans ?_ hb
  calc
    _ = (u+v) * min (volume.real X) (volume.real Y) ^ p := by rw [huv, one_mul]
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h.le (min_le_left _ _) hp.le) hu)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h.le (min_le_right _ _) hp.le) hv)

end Dar.Division
