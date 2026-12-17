module

public import Dar.Competitor
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-!
# Integration over the fibers of a linear map

Equality of all fiber volumes is preserved upon intersecting with
any cylinder, including after an arbitrary translation of the body.
-/

open MeasureTheory Set
open scoped Pointwise

namespace Dar.Schwarz
open Competitor

variable {n r : ℕ} {X Y : Set (E n)}

/-- Fubini's formula for an orthogonal splitting. -/
theorem volume_by_sections (W : Submodule ℝ (E n)) (hx : MeasurableSet X) :
    volume X = ∫⁻ x : Wᗮ, volume {y : W | (x : E n) + (y : E n) ∈ X} := by
  let e : (W × Wᗮ) → E n := W.orthogonalDecomposition.symm ∘ WithLp.toLp 2
  have he : MeasurePreserving e volume volume :=
    W.orthogonalDecomposition.symm.measurePreserving.comp (WithLp.volume_preserving_toLp W Wᗮ)
  rw [← he.measure_preimage hx.nullMeasurableSet,Measure.volume_eq_prod,
    Measure.prod_apply_symm (hx.preimage he.measurable)]
  apply lintegral_congr
  intro x
  congr 1
  ext y
  change (y : E n) + (x : E n) ∈ X ↔ (x : E n) + (y : E n) ∈ X
  rw [add_comm]

variable (T : E n →L[ℝ] E r)

open scoped Classical in
private theorem fiber_cylinder (X : Set (E n)) (A : Set (E r))
    (x : (LinearMap.ker T.toLinearMap)ᗮ) :
    {y : LinearMap.ker T.toLinearMap | (x : E n) + (y : E n) ∈ X ∩ T ⁻¹' A} =
      if T x.val ∈ A then {y : LinearMap.ker T.toLinearMap | (x : E n) + (y : E n) ∈ X}
      else ∅ := by
  classical
  ext y
  by_cases ha : T x.val ∈ A <;> simp [map_add,ha]

private theorem translated_cylinder (X : Set (E n)) (A : Set (E r)) (z : E n) :
    (z +ᵥ X) ∩ T ⁻¹' A = z +ᵥ (X ∩ T ⁻¹' ((T z + ·) ⁻¹' A)) := by
  ext x
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,ha⟩
    exact ⟨y,⟨hy,show T z + T y ∈ A by rw [← map_add]; exact ha⟩,rfl⟩
  · rintro ⟨y,⟨hy,ha⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,show T (z+y) ∈ A by rw [map_add]; exact ha⟩

theorem volume_cylinder_eq (hx : MeasurableSet X) (hy : MeasurableSet Y)
    (hf : ∀ x : (LinearMap.ker T.toLinearMap)ᗮ,
      volume {y : LinearMap.ker T.toLinearMap | (x : E n) + (y : E n) ∈ X} =
      volume {y : LinearMap.ker T.toLinearMap | (x : E n) + (y : E n) ∈ Y})
    {A : Set (E r)} (hA : MeasurableSet A) (z : E n) :
    volume ((z +ᵥ X) ∩ T ⁻¹' A) = volume ((z +ᵥ Y) ∩ T ⁻¹' A) := by
  classical
  have h : MeasurableSet (T ⁻¹' ((T z + ·) ⁻¹' A)) :=
    (hA.preimage (measurable_const.add measurable_id')).preimage T.continuous.measurable
  rw [translated_cylinder,translated_cylinder,measure_vadd,measure_vadd,
    volume_by_sections (LinearMap.ker T.toLinearMap) (hx.inter h),
    volume_by_sections (LinearMap.ker T.toLinearMap) (hy.inter h)]
  apply lintegral_congr
  intro x
  rw [fiber_cylinder,fiber_cylinder]
  split
  · exact hf x
  · rfl

end Dar.Schwarz
