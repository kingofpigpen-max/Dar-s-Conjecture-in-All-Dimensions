module

public import Dar.ScaleShape
public import Dar.ScaleSurface

@[expose] public section

open Set MeasureTheory ConvexBody Filter Topology
open scoped Pointwise RealInnerProductSpace ENNReal NNReal

namespace Dar.Boundary
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 750000
open Competitor

variable {n k r : ℕ} {c d : ℝ} {K Y : ConvexBody (E n)}

/-!
# Scaling curvature densities on a common reference measure

In degree k the factor is the surface Jacobian times the k-th
power of the inverse dilation. The reference measure is unchanged.
-/

variable [NeZero n] {η : Measure (U n)} {X : U n → CurvatureOp n k}
  {K₀ : ConvexBody (E n)}

theorem scaled_integral {Z W : Type*} [MeasurableSpace Z] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {μ : Measure Z} {f : Z → W} (c : ℝ) :
    (∫ x, c • f x ∂μ) = c • ∫ x, f x ∂μ := integral_smul _ _

theorem scaled_integrable {Z W : Type*} [MeasurableSpace Z] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {μ : Measure Z} {f : Z → W} (c : ℝ) (h : Integrable f μ) :
    Integrable (fun x => c • f x) μ := h.smul c

theorem CurvatureDensity.scale (hx : CurvatureDensity η K Y k X)
    (hn : 2 ≤ n) (hkr : k+r+1 = n) (hi : (interior (K : Set (E n))).Nonempty)
    (hc : 0 < c) :
    CurvatureDensity η (c • K) (c • Y) k (fun u => c^r • X u) := by
  have hm : Measurable (dilatePoint (n := n) c) := by unfold dilatePoint; fun_prop
  have hq : Measurable (fun z : U n × E n => curvature (c • Y) k z.2) :=
    (measurable_curvature _ _).comp measurable_snd
  have he : c^(n-1) * (c⁻¹)^k = c^r := by
    rw [show n-1=r+k by omega,pow_add,mul_assoc,inv_pow,mul_inv_cancel₀ (pow_ne_zero k hc.ne'),
      mul_one]
  refine ⟨?_,scaled_integrable (c^r) hx.target,?_⟩
  · rw [dilate_joint hn hc hi]
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    rw [integrable_map_measure hq.aestronglyMeasurable hm.aemeasurable]
    simp only [Function.comp_def,dilatePoint,curvature_dilate hc]
    exact scaled_integrable ((c⁻¹)^k) hx.source
  intro S hS
  rw [scaled_integral (c^r) (f := X),hx.sets S hS,dilate_joint hn hc hi,Measure.restrict_smul,
    integral_smul_measure,ENNReal.toReal_ofReal (pow_nonneg hc.le _),
    setIntegral_map (measurable_fst hS) hq.aestronglyMeasurable hm.aemeasurable]
  simp only [dilatePoint,curvature_dilate hc,scaled_integral,smul_smul,he]
  rfl

omit [NeZero n] in
theorem unscale_body (hd : 0 < d) (he : K = d • K₀) : d⁻¹ • K = K₀ := by
  apply ConvexBody.ext
  rw [he,coe_smul,coe_smul,inv_smul_smul₀ hd.ne']

theorem CurvatureDensity.unscale (hx : CurvatureDensity η K Y k X)
    (hn : 2 ≤ n) (hkr : k+r+1 = n) (hi : (interior (K : Set (E n))).Nonempty)
    (hd : 0 < d) (he : K = d • K₀) :
    CurvatureDensity η K₀ (d⁻¹ • Y) k (fun u => (d^r)⁻¹ • X u) := by
  have h := CurvatureDensity.scale hx hn hkr hi (inv_pos.mpr hd)
  rwa [unscale_body hd he,inv_pow] at h

theorem unscale_ac (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    (hd : 0 < d) (he : K = d • K₀) (hx : (joint K).map Prod.fst ≪ η) :
    (joint K₀).map Prod.fst ≪ η := by
  have hc := inv_pos.mpr hd
  rw [← unscale_body hd he,joint_fst hn (dilate_interior hc hi),Cut.areaMeasure_smul (by omega) _ hc]
  rw [joint_fst hn hi] at hx
  exact hx.smul_left _

end Dar.Boundary
