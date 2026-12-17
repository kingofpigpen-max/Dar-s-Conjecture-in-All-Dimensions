module

public import Dar.DiskOrder
public import Dar.ScaleContacts
public import PaperLib.Geometry.Convex.MixedVolume.MinkowskiTheorem

@[expose] public section

/-!
# A summand criterion in the plane

The perimeter measure is additive. If the perimeter of K dominates
that of Z as measures, the difference plus the perimeter of K is
centered and spans the plane. Minkowski existence and uniqueness
then give a decomposition of K+K.
-/

open MeasureTheory Set ConvexBody Convex
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Dar.Boundary.Ellipsoid
open Competitor
variable {K Z : ConvexBody (E 2)} {a : ℝ}

theorem perimeter_add (X Y : ConvexBody (E 2)) :
    areaMeasure 1 (X+Y) = areaMeasure 1 X + areaMeasure 1 Y := by
  simp only [areaMeasure_eq_mixedSurfaceAreaMeasure]
  have he (T : ConvexBody (E 2)) :
      (fun _ : Fin 1 => T) = Function.update (fun _ => X) 0 T := by
    funext i
    rw [Subsingleton.elim i 0,Function.update_self]
  rw [he (X+Y),mixedSurfaceAreaMeasure_update_add,← he,← he]

theorem full_add {n : ℕ} {X : ConvexBody (E n)}
    (hx : (interior (X : Set (E n))).Nonempty) (Y : ConvexBody (E n)) :
    (interior (↑(X+Y) : Set (E n))).Nonempty := by
  rw [coe_add]
  exact (hx.add Y.nonempty).mono
    (interior_maximal (add_subset_add interior_subset Subset.rfl) isOpen_interior.add_right)

theorem double_sum (hk : (interior (K : Set (E 2))).Nonempty)
    (h : areaMeasure 1 Z ≤ areaMeasure 1 K) :
    ∃ Y : ConvexBody (E 2), ∃ z : E 2, z +ᵥ (Y+Z) = K+K := by
  let μ := areaMeasure 1 K - areaMeasure 1 Z + areaMeasure 1 K
  have : IsFiniteMeasure (areaMeasure 1 K - areaMeasure 1 Z) :=
    isFiniteMeasure_of_le _ Measure.sub_le
  have eq : μ + areaMeasure 1 Z = areaMeasure 1 (K+K) := by
    rw [perimeter_add,show μ = _ from rfl,add_right_comm,Measure.sub_add_cancel_of_le h]
  have hi (ν : Measure (U 2)) [IsFiniteMeasure ν] : Integrable (fun u : U 2 => u.val) ν :=
    continuous_subtype_val.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hc := integral_coe_areaMeasure_eq_zero 1 (K+K)
  rw [← eq,integral_add_measure (hi μ) (hi _),integral_coe_areaMeasure_eq_zero,add_zero] at hc
  have hp := ((exists_nonempty_interior_areaMeasure_eq_iff (by decide : 2 ≤ 2)
    (areaMeasure 1 K)).mp ⟨K,hk,rfl⟩).2
  have hs : areaMeasure 1 K ≤ μ := Measure.le_add_left le_rfl
  obtain ⟨Y,hY,hμ⟩ := exists_areaMeasure_eq (by decide : 2 ≤ 2) μ hc
    (fun u => ne_of_gt ((pos_of_ne_zero (hp u)).trans_le (hs _)))
  refine ⟨Y,exists_vadd_eq_of_areaMeasure_eq (by decide : 2 ≤ 2)
    (full_add hY Z) (full_add hk K) ?_⟩
  change areaMeasure 1 (Y+Z) = areaMeasure 1 (K+K)
  rw [perimeter_add Y Z,hμ,eq]

theorem planar_defect (hk : (interior (K : Set (E 2))).Nonempty)
    (ha : 0 < a) (h : ENNReal.ofReal a • areaMeasure 1 Z ≤ areaMeasure 1 K)
    (x y : E 2) :
    K.innerSupportFun (x+y) - (a/2) * Z.innerSupportFun (x+y) ≤
      (K.innerSupportFun x - (a/2) * Z.innerSupportFun x) +
      (K.innerSupportFun y - (a/2) * Z.innerSupportFun y) := by
  have hZ : areaMeasure 1 (a • Z) ≤ areaMeasure 1 K := by
    simpa using (Cut.areaMeasure_smul (by decide : 0 < 2) Z ha).trans_le
      (by simpa using h)
  obtain ⟨Y,z,he⟩ := double_sum hk hZ
  have he' (v : E 2) := congrArg (fun X : ConvexBody (E 2) => X.innerSupportFun v) he
  simp only [innerSupportFun_vadd,innerSupportFun_add,innerSupportFun_smul ha.le] at he'
  have hxy := he' (x+y)
  rw [inner_add_right] at hxy
  linarith only [he' x,he' y,hxy,Y.innerSupportFun_add_le x y]

end Dar.Boundary.Ellipsoid
