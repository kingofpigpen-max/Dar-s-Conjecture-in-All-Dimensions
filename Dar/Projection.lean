module

public import Dar.AreaTest
public import PaperLib.Geometry.Convex.MixedVolume.CauchyProjection
public import PaperLib.Geometry.Convex.LpMinkowski.SurfaceArea

@[expose] public section

/-!
# Projection and singleton tests

The segment with endpoints `-x, x` has support function `|⟪x, u⟫|`.
Its mixed volume with `n-1` copies of the body computes twice the
projection volume after multiplication by `n`. This gives the factor
one half in the test on the sphere.
-/

open MeasureTheory Metric Set ConvexBody
open scoped RealInnerProductSpace

namespace Dar

local notation "E" n:max => EuclideanSpace ℝ (Fin n)
local notation "S" n:max => (sphere (0 : E n) 1)

variable {n : ℕ}

/-- Cauchy's test with its projection-volume normalization. -/
theorem Test.halfCosine (x : E n) : Test (fun u : S n => |⟪x, u.val⟫| / 2) :=
  .continuous ((continuous_const.inner continuous_subtype_val).abs.div_const _)
    (fun _ => div_nonneg (abs_nonneg _) (by norm_num))

/-- Evaluation of the singleton test records the mass at one normal. -/
theorem Test.singleton_integral (v : S n) (μ : Measure (S n)) :
    (∫ u, ({v} : Set (S n)).indicator (fun _ => (1 : ℝ)) u ∂μ) = μ.real {v} :=
  integral_indicator_one (measurableSet_singleton v)

/-- Cauchy's formula in terms of the surface area measure used in the
Wulff variation. The unit vector already implies positive dimension. -/
theorem projVol_eq_integral (K : ConvexBody (E n)) (h0 : (0 : E n) ∈ interior (K : Set (E n)))
    {x : E n} (hx : ‖x‖ = 1) :
    K.projVol (orthHyperplaneProj hx) =
      ∫ u : S n, |⟪x, u.val⟫| / 2 ∂Convex.lpSurfaceAreaMeasure 1 K := by
  have hn : 1 ≤ n := by
    by_contra h
    have : n = 0 := by omega
    subst n
    simp [Subsingleton.elim x 0] at hx
  have he : mixedQuermassintegral 0 K (symmSegment x) =
      mixedVolume (fun i : Fin n => if i.val < n - 1 then K else symmSegment x) := by
    rw [mixedQuermassintegral_def]
    congr 1
    funext i
    by_cases h : i.val < n - 1
    · simp [h, show i.val + 1 < n by omega]
    · simp [h, show i.val + 1 = n by omega]
  have hv := cauchy_projection_formula K hx (orthHyperplaneProj_apply_self hx)
  have hm := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure hn le_rfl K (symmSegment x)
  rw [Nat.sub_self] at hm
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← he, hm, mul_inv_cancel_left₀ hn'] at hv
  simp only [innerSupportFun_symmSegment] at hv
  rw [Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure hn K h0, integral_div, hv]
  ring

end Dar
