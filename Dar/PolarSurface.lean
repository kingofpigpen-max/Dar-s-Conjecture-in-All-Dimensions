module

public import Dar.Rolling
public import PaperLib.Geometry.Convex.LpMinkowski.SurfaceArea

@[expose] public section

/-!
# Angular bounds for surface area

The radial formula introduces two densities, the reciprocal support
function on the normal sphere and a power of the radial function on
the direction sphere. Both admit uniform positive bounds.
-/

open MeasureTheory Set Metric ConvexBody Convex
open scoped ENNReal

namespace Dar.Rolling
open Competitor

private theorem integral_bounds {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] {f : α → ℝ} (hf : Continuous f) (hp : ∀ x, 0 < f x) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ (μ : Measure α) (s : Set α),
      ENNReal.ofReal a * μ s ≤ ∫⁻ x in s, ENNReal.ofReal (f x) ∂μ ∧
      (∫⁻ x in s, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal b * μ s := by
  obtain ⟨a,ha,hl⟩ := isCompact_univ.exists_forall_le' hf.continuousOn (fun x _ => hp x)
  obtain ⟨b,hu⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨a,max a b,ha,ha.trans_le (le_max_left _ _),fun μ s => ?_⟩
  rw [← setLIntegral_const, ← setLIntegral_const]
  refine ⟨lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hl x (mem_univ x)),
    lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_⟩
  exact (le_abs_self _).trans ((hu x (mem_univ x)).trans (le_max_right _ _))

/-- The area measure of a closed set of normals is comparable to the
spherical measure of its reverse radial Gauss image. -/
theorem angular_surface {n : ℕ} {K : ConvexBody (E n)} (hn : 2 ≤ n)
    (hK : (0 : E n) ∈ interior (K : Set (E n))) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ s : Set (U n), IsClosed s →
      ENNReal.ofReal a * (volume : Measure (E n)).toSphere (reverseRadialGaussImage K s)
        ≤ areaMeasure (n-1) K s ∧
      areaMeasure (n-1) K s ≤
        ENNReal.ofReal b * (volume : Measure (E n)).toSphere (reverseRadialGaussImage K s) := by
  let d := Module.finrank ℝ (E n)
  have hd : 0 < d := by simpa [d,E] using (show 0 < n by omega)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have star := isStarBody_of_isCompact_convex K.isCompact K.convex hK
  have hc : Continuous (fun u : U n => K.innerSupportFun u.val ^ (-(1 : ℝ))) :=
    (continuous_innerSupportFun_sphere K).rpow_const fun u => Or.inl (support_pos hK u).ne'
  have hr : Continuous (fun u : U n =>
      (d : ℝ)⁻¹ * radialFun (K : Set (E n)) u.val ^ (d : ℝ)) :=
    continuous_const.mul (star.continuous_radialFun.rpow_const fun _ => Or.inr hd'.le)
  obtain ⟨a,b,ha,hb,hg⟩ := integral_bounds hc
    (fun u => Real.rpow_pos_of_pos (support_pos hK u) _)
  obtain ⟨c,e,hc',he,hf⟩ := integral_bounds hr (by
    intro u
    have hu : u.val ≠ 0 := by
      intro h
      have hm := mem_sphere_zero_iff_norm.mp u.property
      simp [h] at hm
    exact mul_pos (inv_pos.mpr hd') (Real.rpow_pos_of_pos
      (radialFun_pos_of_zero_mem_interior K.isCompact hK hu) _))
  refine ⟨d * (a*c),d * (b*e),by positivity,by positivity,fun s hs => ?_⟩
  have hg' := hg (dualCurvatureMeasure d K (closedBall (0 : E n) 1)) s
  have hf' := hf (volume : Measure (E n)).toSphere (reverseRadialGaussImage K s)
  have hμ := dualCurvatureMeasure_apply (d : ℝ) K hK (closedBall (0 : E n) 1) hs.measurableSet
  simp only [← show d = Module.finrank ℝ (E n) from rfl, sub_self, Real.rpow_zero, mul_one] at hμ
  rw [← hμ] at hf'
  rw [← lpSurfaceAreaMeasure_one_eq_areaMeasure (by omega) K hK, lpSurfaceAreaMeasure_def,
    lpDualCurvatureMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ hs.measurableSet,
    ENNReal.ofReal_mul hd'.le, ENNReal.ofReal_mul hd'.le, ENNReal.ofReal_natCast,
    ENNReal.ofReal_mul ha.le, ENNReal.ofReal_mul hb.le, mul_assoc, mul_assoc,
    mul_assoc, mul_assoc]
  exact ⟨mul_le_mul_right (le_trans (mul_le_mul_right hf'.1 _) hg'.1) _,
    mul_le_mul_right (hg'.2.trans (mul_le_mul_right hf'.2 _)) _⟩

end Dar.Rolling
