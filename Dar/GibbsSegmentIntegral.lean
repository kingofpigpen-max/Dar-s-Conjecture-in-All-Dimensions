module

public import Dar.GibbsSegment
public import Dar.GibbsMaps

@[expose] public section

/-!
# Integration on the first half of the homotopy

For each fixed averaging parameter the path of the base point is
injective. The absolute Jacobian is bounded below by 2 to the power
−n. Changing variables gives a bound independent of the parameter.
-/

open Module Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace ENNReal

namespace Dar.Gibbs
open Competitor

variable {n : ℕ} {F : E n → ℝ} {A : E n →L[ℝ] E n} {h C : ℝ} {S : Set (E n)}

namespace Potential

variable [NeZero n] (H : Potential F) (hh : 0 < h) {z : E n}
include H hh

theorem derivative_T_nonneg (u : E n) (hz : ‖z‖ ≤ smallRadius n) (v : E n) :
    0 ≤ ⟪fderiv ℝ (T F h z) u v,v⟫ := by
  obtain ⟨M,_,hm,he⟩ := H.derivative_T hh u z hz
  rw [he,smul_apply,real_inner_smul_left,ContinuousLinearMap.comp_apply,
    (H.axis_pos hh u).inner_left_eq_inner_right,ContinuousLinearMap.comp_apply]
  exact mul_nonneg (inv_nonneg.mpr hh.le) ((by positivity : 0 ≤ ‖axis F h u v‖^2/2).trans (hm _))

theorem segment_integral (hz : ‖z‖ ≤ smallRadius n) {s : ℝ} (hs : s ∈ Icc (0:ℝ) (1/2))
    (hS : MeasurableSet S) {g : E n → ℝ} (hm : Measurable g) (hp : ∀ x, 0 ≤ g x)
    (hg : Integrable g volume) :
    IntegrableOn (fun y => g ((1-s) • y + s • T F h z (gradient F y))) S volume ∧
      (∫ y in S, g ((1-s) • y + s • T F h z (gradient F y))) ≤
        (2:ℝ)^n * ∫ x, g x := by
  let D := S ∩ {x | DifferentiableAt ℝ (gradient F) x}
  have hD : MeasurableSet D := hS.inter (measurableSet_of_differentiableAt ℝ _)
  obtain ⟨L,hl⟩ := H.lip
  have he : S =ᵐ[volume] D := by
    filter_upwards [hl.ae_differentiableAt (μ:=volume)] with x hx
    exact ⟨fun h => ⟨h,hx⟩,fun h => h.1⟩
  let G := T F h z
  let P := interpolate F G s
  let J := fun x => (1-s) • ContinuousLinearMap.id ℝ (E n) +
    s • (fderiv ℝ G (gradient F x)).comp (fderiv ℝ (gradient F) x)
  have hG : Differentiable ℝ G := (H.smooth_T hh z).differentiable (by simp)
  have hP : Continuous P := by
    unfold P interpolate
    have h₁ := hl.continuous
    have h₂ := hG.continuous
    fun_prop
  have hj : ∀ x ∈ D, HasFDerivWithinAt P (J x) D x := by
    intro x hx
    have hd : DifferentiableAt ℝ (gradient F) x := hx.2
    exact (((hasFDerivAt_id x (𝕜:=ℝ)).const_smul (1-s)).add
      (((hG _).hasFDerivAt.comp x hd.hasFDerivAt).const_smul s)).hasFDerivWithinAt
  have hi : InjOn P D :=
    (interpolate_injective H.convex H.diff (H.strict_T hh hz) hs).injOn
  have hI := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hD hj hi g).mp
    hg.integrableOn
  have hd (x : E n) : 1 ≤ (2:ℝ)^n * |(J x).det| :=
    segment_det (H.derivative_T_nonneg hh _ hz) (positive_hessian H.convex H.diff x) hs
  let b := fun x => (2:ℝ)^n * (|(J x).det| • g (P x))
  have hb : IntegrableOn b D volume := hI.const_mul _
  have hle (x : E n) : g (P x) ≤ b x := by
    unfold b
    rw [smul_eq_mul,← mul_assoc]
    exact le_mul_of_one_le_left (hp _) (hd x)
  have hgp : IntegrableOn (g ∘ P) D volume := by
    refine Integrable.mono' hb (hm.comp hP.measurable).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Function.comp_apply,Real.norm_of_nonneg (hp _)]
    exact hle x
  refine ⟨(integrableOn_congr_set_ae he).mpr hgp,?_⟩
  rw [Measure.restrict_congr_set he]
  refine (integral_mono hgp hb hle).trans ?_
  unfold b
  rw [integral_const_mul,← integral_image_eq_integral_abs_det_fderiv_smul volume hD hj hi]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hg (Eventually.of_forall hp)) (by positivity)

end Potential
end Dar.Gibbs
