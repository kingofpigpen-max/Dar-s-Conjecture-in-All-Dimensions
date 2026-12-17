module

public import Dar.BoundaryShift
public import Mathlib.Analysis.Convex.Gauge

@[expose] public section

/-!
# Radial projection onto the boundary

The gauge gives the boundary point on any open ray. The definition
at zero is immaterial for integration in positive dimension.
-/

open MeasureTheory Metric Convex ConvexBody Filter Set Topology
open scoped Pointwise ENNReal RealInnerProductSpace

namespace Dar.Boundary
open Competitor

variable {n : ℕ} {K : ConvexBody (E n)} {x : E n}


noncomputable def radial (K : ConvexBody (E n)) (a : E n) : E n :=
  (gauge (K : Set (E n)) a)⁻¹ • a

theorem radial_gauge_pos (hi : (0 : E n) ∈ interior (K : Set (E n))) (hx : x ≠ 0) :
    0 < gauge (K : Set (E n)) x :=
  (gauge_pos (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp hi))
    ((NormedSpace.isVonNBounded_iff ℝ).mpr K.isCompact.isBounded)).mpr hx

theorem radial_mem_frontier (hi : (0 : E n) ∈ interior (K : Set (E n))) (hx : x ≠ 0) :
    radial K x ∈ frontier (K : Set (E n)) := by
  apply (gauge_eq_one_iff_mem_frontier K.convex (mem_interior_iff_mem_nhds.mp hi)).mp
  have h := radial_gauge_pos hi hx
  rw [radial,gauge_smul_of_nonneg (inv_nonneg.mpr h.le),smul_eq_mul,inv_mul_cancel₀ h.ne']

theorem radial_continuousAt (hi : (0 : E n) ∈ interior (K : Set (E n))) (hx : x ≠ 0) :
    ContinuousAt (radial K) x :=
  ((continuous_gauge K.convex (mem_interior_iff_mem_nhds.mp hi)).continuousAt.inv₀
    (radial_gauge_pos hi hx).ne').smul continuousAt_id

theorem radial_measurable (hi : (0 : E n) ∈ interior (K : Set (E n))) :
    Measurable (radial K) :=
  (continuous_gauge K.convex (mem_interior_iff_mem_nhds.mp hi)).measurable.inv.smul measurable_id

theorem radial_fixed (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hx : x ∈ frontier (K : Set (E n))) : radial K x = x := by
  rw [radial,(gauge_eq_one_iff_mem_frontier K.convex
    (mem_interior_iff_mem_nhds.mp hi)).mpr hx,inv_one,one_smul]

theorem radial_smul (K : ConvexBody (E n)) (x : E n) {t : ℝ} (ht : 0 < t) :
    radial K (t • x) = radial K x := by
  rw [radial,radial,gauge_smul_of_nonneg ht.le,smul_eq_mul,mul_inv_rev,smul_smul,
    mul_assoc,inv_mul_cancel₀ ht.ne',mul_one]

end Dar.Boundary
