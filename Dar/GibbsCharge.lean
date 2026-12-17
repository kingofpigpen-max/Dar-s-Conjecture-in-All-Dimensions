module

public import Dar.GibbsCenter
public import Dar.GibbsKernel

@[expose] public section

/-!
# A uniform integral bound for the Jacobian weight

The exceptional set where the gradient has no derivative is null.
On its complement the integral equals the volume of the image under
the sum of the identity and the center map.
-/

open Module Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace ENNReal

namespace Dar.Gibbs
open Competitor

variable {n : ℕ} {F : E n → ℝ} {A : E n →L[ℝ] E n} {h C : ℝ} {S : Set (E n)}

namespace Potential

variable [NeZero n] (H : Potential F)
include H

theorem charge_bound (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : Set (E n), MeasurableSet J → J ⊆ closedBall (0:E n) R →
      ∀ h ∈ Ioc (0:ℝ) 1, IntegrableOn (charge F h) J ∧ ∫ y in J, charge F h y ≤ C := by
  obtain ⟨M,hM⟩ := H.centerMap_bound R
  have hm := (isCompact_closedBall (0:E n) M).measure_lt_top (μ:=volume)
  refine ⟨volume.real (closedBall (0:E n) M) + 1,
    add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one,?_⟩
  intro J hj hsub h hh
  let D := J ∩ {x | DifferentiableAt ℝ (gradient F) x}
  have hD : MeasurableSet D := hj.inter (measurableSet_of_differentiableAt ℝ _)
  obtain ⟨L,hl⟩ := H.lip
  have he : J =ᵐ[volume] D := by
    filter_upwards [hl.ae_differentiableAt (μ:=volume)] with x hx
    exact ⟨fun h => ⟨h,hx⟩,fun h => h.1⟩
  have hd : ∀ x ∈ D, HasFDerivWithinAt (centerMap F h) (centerJac F h x) D x :=
    fun x hx => (H.centerMap_deriv hh.1 hx.2).hasFDerivWithinAt
  have hin : InjOn (centerMap F h) D := (H.centerMap_injective hh.1).injOn
  have hs : centerMap F h '' D ⊆ closedBall 0 M :=
    (image_mono (inter_subset_left.trans hsub)).trans (hM h hh).image_subset
  have hf : (fun x => |(centerJac F h x).det| • (1:ℝ)) = charge F h := by
    funext x
    rw [H.centerJac_det hh.1,smul_eq_mul,mul_one]
    exact abs_of_nonneg (H.charge_nonneg hh.1 x)
  have hI := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hD hd hin
    (fun _ => (1:ℝ))).mp (integrableOn_const ((measure_mono hs).trans_lt hm).ne)
  have heq := integral_image_eq_integral_abs_det_fderiv_smul volume hD hd hin (fun _ => (1:ℝ))
  rw [hf] at hI heq
  refine ⟨(integrableOn_congr_set_ae he).mpr hI,?_⟩
  rw [Measure.restrict_congr_set he,← heq,setIntegral_const,smul_eq_mul,mul_one]
  exact (measureReal_mono hs hm.ne).trans (le_add_of_nonneg_right zero_le_one)

end Potential
end Dar.Gibbs
