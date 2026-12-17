module

public import Dar.Boundary
public import Dar.PolarSurface

@[expose] public section

/-!
# The Gauss image of boundary measure

Radial coordinates identify Hausdorff measure on the boundary with
a weighted spherical measure. At almost every direction the selected
normal coincides with the radial Gauss map. Its Jacobian factor splits
into the radial power and the reciprocal support function occurring
in the first surface area measure.
-/

open MeasureTheory Metric Set Convex ConvexBody
open scoped ENNReal

namespace Dar.Boundary
open Competitor

private theorem map_density {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : Measurable f)
    {D W : α → ℝ≥0∞} {G : β → ℝ≥0∞} (hD : Measurable D) (hG : Measurable G)
    {r : ℝ≥0∞} (hr : r ≠ ∞) (h : ∀ᵐ x ∂μ, W x = r * (D x * G (f x))) :
    (μ.withDensity W).map f = r • (((μ.withDensity D).map f).withDensity G) := by
  have he : μ.withDensity W = r • μ.withDensity (D * (G ∘ f)) := by
    rw [← withDensity_smul' _ _ hr]
    exact withDensity_congr_ae h
  rw [he, Measure.map_smul _ hf.aemeasurable]
  apply congrArg (fun ν : Measure β => r • ν)
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    setLIntegral_map hs hG hf]
  exact (setLIntegral_withDensity_eq_setLIntegral_mul _ hD (hG.comp hf) (hf hs)).symm

private theorem jacobian {n : ℕ} (hn : 2 ≤ n) {ρ t : ℝ} (hρ : 0 ≤ ρ) :
    ENNReal.ofReal (ρ^n / t) = (n : ℝ≥0∞) *
      (ENNReal.ofReal ((n : ℝ)⁻¹ * ρ ^ (n : ℝ)) * ENNReal.ofReal (t ^ (-(1 : ℝ)))) := by
  have h : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Real.rpow_natCast,Real.rpow_neg_one, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul h.le,
    ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul, div_eq_mul_inv]

variable {n : ℕ} {K : ConvexBody (E n)}

private noncomputable def weight (K : ConvexBody (E n)) (u : U n) :=
  ENNReal.ofReal (radialFun (K : Set (E n)) u.val ^ (n-1) /
    radialCosAngle (K : Set (E n)) u)

private theorem surf_eq (hn : 2 ≤ n) (hK : (0 : E n) ∈ interior (K : Set (E n))) :
    surf K = ((volume : Measure (E n)).toSphere.withDensity (weight K)).map
      (radialBoundaryMap (K : Set (E n))) :=
  euclideanHausdorffMeasure_restrict_frontier_eq_map_radial hn K.isCompact K.convex hK

/-- Almost every boundary point has a unique outer unit normal. -/
theorem ae_unique_origin (hn : 2 ≤ n) (hK : (0 : E n) ∈ interior (K : Set (E n))) :
    ∀ᵐ x ∂surf K, ∃! u : U n, K.IsOuterNormal x u.val := by
  rw [surf_eq hn hK, (measurableEmbedding_radialBoundaryMap K.isCompact K.convex hK).ae_map_iff]
  exact (ae_existsUnique_isOuterNormal_radialBoundaryMap K hK).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

variable [NeZero n]

private theorem normal_radial (hK : (0 : E n) ∈ interior (K : Set (E n))) :
    normal K ∘ radialBoundaryMap (K : Set (E n)) =ᵐ[(volume : Measure (E n)).toSphere]
      radialGaussMap K := by
  filter_upwards [ae_existsUnique_isOuterNormal_radialBoundaryMap K hK] with u hu
  have h := isOuterNormal_radialGaussMap K hK u
  exact hu.unique (normal_spec ⟨0,hK⟩ h.mem_frontier) h

/-- The choice of outer unit normal is measurable for the completion
of boundary area. -/
theorem ae_normal_origin (hn : 2 ≤ n) (hK : (0 : E n) ∈ interior (K : Set (E n))) :
    AEMeasurable (normal K) (surf K) := by
  rw [surf_eq hn hK,
    (measurableEmbedding_radialBoundaryMap K.isCompact K.convex hK).aemeasurable_map_iff]
  exact ((aemeasurable_radialGaussMap K hK).congr (normal_radial hK).symm).mono_ac
    (withDensity_absolutelyContinuous _ _)

/-- Sending each boundary point to its outer unit normal gives the
top area measure. -/
theorem area_map_origin (hn : 2 ≤ n) (hK : (0 : E n) ∈ interior (K : Set (E n))) :
    (surf K).map (normal K) = areaMeasure (n-1) K := by
  have hm := ae_normal_origin hn hK
  have hb := measurableEmbedding_radialBoundaryMap K.isCompact K.convex hK
  have hg := aemeasurable_radialGaussMap K hK
  have hdim : Module.finrank ℝ (E n) = n := by simp [E]
  rw [surf_eq hn hK] at hm ⊢
  rw [hm.map_map_of_aemeasurable hb.measurable.aemeasurable,
    Measure.map_congr (((normal_radial hK).trans hg.ae_eq_mk).filter_mono
      (withDensity_absolutelyContinuous _ _).ae_le),
    ← lpSurfaceAreaMeasure_one_eq_areaMeasure (by omega) K hK, lpSurfaceAreaMeasure_def,
    lpDualCurvatureMeasure_def, dualCurvatureMeasure_def _ K hK]
  simp only [hdim, sub_self, Real.rpow_zero, mul_one]
  refine map_density hg.measurable_mk ?_ ?_ (by simp) ?_
  · have star := isStarBody_of_isCompact_convex K.isCompact K.convex hK
    exact (continuous_const.mul (star.continuous_radialFun.rpow_const
      (fun _ => Or.inr (Nat.cast_nonneg n)))).measurable.ennreal_ofReal
  · exact ((continuous_innerSupportFun_sphere K).rpow_const
      (fun u => Or.inl (Rolling.support_pos hK u).ne')).measurable.ennreal_ofReal
  · filter_upwards [ae_differentiableAt_radialExt_of_finiteDimensional K hK,
      hg.ae_eq_mk] with u hu he
    unfold weight
    rw [← he, radialFun_pow_div_radialCosAngle_eq_div_innerSupportFun (by omega) K hK hu
      (isOuterNormal_radialGaussMap K hK u)]
    exact jacobian hn (radialFun_nonneg _ _)

end Dar.Boundary
