module

public import Dar.DiskMeasure
public import Dar.CouplingRepresentation

@[expose] public section

/-!
# Order of the perimeter measures on all two-dimensional projections

Test on the ambient sphere, then restrict the resulting measures
to the great circle and cancel the common positive factor.
-/

open MeasureTheory Metric Set ConvexBody Filter Topology Convex
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary.Ellipsoid
open Competitor

variable {k : ℕ} (V : Submodule ℝ (E (k+2))) (e : Vᗮ ≃ₗᵢ[ℝ] E 2)
  (K L : ConvexBody (E (k+2)))

variable {K} {Z : ConvexBody (E (k+2))} {a : ℝ}

theorem TestOrder.measure (h : TestOrder a Z K) (ha : 0 ≤ a) :
    ENNReal.ofReal a • diskArea V Z ≤ diskArea V K := by
  have : IsFiniteMeasure (ENNReal.ofReal a • diskArea V Z) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  apply Coupling.le_of_tests
  intro f hf
  rw [integral_smul_measure,ENNReal.toReal_ofReal ha,smul_eq_mul]
  exact h.linear_test V 0 f.continuous (fun x => hf x)

theorem TestOrder.perimeter (h : TestOrder a Z K) (ha : 0 ≤ a)
    (hv : Module.finrank ℝ V = k) :
    ENNReal.ofReal a • areaMeasure 1 (Z.map (planeMap V e)) ≤
      areaMeasure 1 (K.map (planeMap V e)) := by
  have hm := h.measure V ha
  rw [diskArea_eq V e Z hv,diskArea_eq V e K hv] at hm
  apply Measure.le_iff.mpr
  intro S _
  have h' := hm (liftNormal V e '' S)
  have he := liftNormal_embedding V e
  simp only [smul_apply,smul_eq_mul,he.map_apply,
    Set.preimage_image_eq _ he.injective] at h' ⊢
  rw [mul_left_comm] at h'
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (planeFactor_pos V)).ne'
    ENNReal.ofReal_ne_top).mp h'

end Dar.Boundary.Ellipsoid
