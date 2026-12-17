module

public import Dar.GibbsFactor
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section

/-!
# The image of a section in covariance coordinates

The map is the sum of the rescaled position and the rescaled
gradient. Monotonicity of the gradient makes it one-to-one.
The two bounds on a section put its image in a fixed ball.
-/

open Module Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace ENNReal

namespace Dar.Gibbs
open Competitor

variable {n : ℕ} {F : E n → ℝ} {A : E n →L[ℝ] E n} {h C : ℝ} {S : Set (E n)}

noncomputable def graph (A : E n →L[ℝ] E n) (F : E n → ℝ) (h : ℝ)
    (w v x : E n) := A.inverse (x-w) + h⁻¹ • A (gradient F x-v)

noncomputable def jac (A B : E n →L[ℝ] E n) (h : ℝ) :=
  A.inverse + h⁻¹ • A.comp B

theorem graph_injective (hc : ConvexOn ℝ univ F) (hd : Differentiable ℝ F)
    (hA : A.IsPositive) (hi : A.IsInvertible) (hh : 0 < h) (w v : E n) :
    Function.Injective (graph A F h w v) := by
  intro x y he
  have h₁ : A (A.inverse (x-y)) = x-y := (hi.inverse_apply_eq.mp rfl).symm
  have he' : A.inverse (x-y) + h⁻¹ • A (gradient F x-gradient F y) = 0 := by
    unfold graph at he
    rw [← sub_sub_sub_cancel_right x y w,← sub_sub_sub_cancel_right (gradient F x)
      (gradient F y) v,map_sub A.inverse,map_sub A,smul_sub,sub_add_sub_comm,he,sub_self]
  have hp := congrArg (fun z => ⟪z,A.inverse (x-y)⟫) he'
  simp only [inner_add_left,real_inner_self_eq_norm_sq,real_inner_smul_left,
    hA.inner_left_eq_inner_right,h₁,inner_zero_left] at hp
  have ha : A.inverse (x-y) = 0 := by
    apply norm_eq_zero.mp
    nlinarith [mul_nonneg (inv_nonneg.mpr hh.le) (monotone_gradient hc hd y x)]
  rw [ha,map_zero] at h₁
  exact sub_eq_zero.mp h₁.symm

theorem graph_deriv (A : E n →L[ℝ] E n) (h : ℝ) (w v : E n) {x : E n}
    (hx : DifferentiableAt ℝ (gradient F) x) :
    HasFDerivAt (graph A F h w v) (jac A (fderiv ℝ (gradient F) x) h) x := by
  have h₁ : HasFDerivAt (fun x => A.inverse (x-w)) A.inverse x := by
    simp only [map_sub]
    exact A.inverse.hasFDerivAt.sub_const _
  exact h₁.add ((A.hasFDerivAt.comp x (hx.hasFDerivAt.sub_const v)).const_smul h⁻¹)

theorem jacobian {B : E n →L[ℝ] E n} (hA : A.IsPositive) (hi : A.IsInvertible)
    (hb : B.IsPositive) (hh : 0 < h) :
    |(jac A B h).det| • A.det = factor A B h := by
  have he : (jac A B h).toLinearMap ∘ₗ A.toLinearMap =
      1 + h⁻¹ • (A.toLinearMap ∘ₗ B.toLinearMap ∘ₗ A.toLinearMap) := by
    ext x : 1
    change A.inverse (A x) + h⁻¹ • A (B (A x)) = x + h⁻¹ • A (B (A x))
    rw [hi.inverse_apply_eq.mpr rfl]
  have hp : 0 ≤ A.det := positive_det hA.toLinearMap
  have hf : (jac A B h).det * A.det = factor A B h := by
    change LinearMap.det _ * LinearMap.det _ = LinearMap.det _
    rw [← LinearMap.det_comp,he]
  rw [smul_eq_mul,← abs_of_nonneg hp,← abs_mul,hf,abs_of_nonneg (factor_nonneg hA hb hh)]

theorem graph_image (hh : 0 < h) (w v : E n)
    (h₁ : ∀ x ∈ S, ‖A.inverse (x-w)‖ ≤ C)
    (h₂ : ∀ x ∈ S, ‖A (gradient F x-v)‖ ≤ C*h) :
    graph A F h w v '' S ⊆ closedBall 0 (2*C) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_closedBall,dist_zero_right,graph,two_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add (h₁ _ hx) ?_
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hh.le),inv_mul_le_iff₀ hh,mul_comm h]
  exact h₂ x hx

theorem factor_integral (hc : ConvexOn ℝ univ F) (hd : Differentiable ℝ F)
    (hl : ∃ L, LipschitzWith L (gradient F)) (hA : A.IsPositive) (hi : A.IsInvertible)
    (hh : 0 < h) (hC : 0 < C) (w v : E n) (hs : MeasurableSet S)
    (h₁ : ∀ x ∈ S, ‖A.inverse (x-w)‖ ≤ C)
    (h₂ : ∀ x ∈ S, ‖A (gradient F x-v)‖ ≤ C*h) :
    let f := fun x => factor A (fderiv ℝ (gradient F) x) h
    IntegrableOn f S ∧ (∀ x, 0 ≤ f x) ∧
      ∫ x in S, f x ≤ (2*C)^n * volume.real (closedBall (0:E n) 1) * A.det := by
  let D := S ∩ {x | DifferentiableAt ℝ (gradient F) x}
  have hD : MeasurableSet D := hs.inter (measurableSet_of_differentiableAt ℝ _)
  obtain ⟨L,hl⟩ := hl
  have he : S =ᵐ[volume] D := by
    filter_upwards [hl.ae_differentiableAt (μ:=volume)] with x hx
    exact ⟨fun h => ⟨h,hx⟩,fun h => h.1⟩
  let g := graph A F h w v
  let J := fun x => jac A (fderiv ℝ (gradient F) x) h
  have hj : ∀ x ∈ D, HasFDerivWithinAt g (J x) D x :=
    fun x hx => (graph_deriv A h w v hx.2).hasFDerivWithinAt
  have hin : InjOn g D := (graph_injective hc hd hA hi hh w v).injOn
  have hsub : g '' D ⊆ closedBall 0 (2*C) :=
    (image_mono inter_subset_left).trans (graph_image hh w v h₁ h₂)
  have hm := (isCompact_closedBall (0:E n) (2*C)).measure_lt_top (μ:=volume)
  have hf : (fun x => |(J x).det| • A.det) =
      fun x => factor A (fderiv ℝ (gradient F) x) h :=
    funext fun x => jacobian hA hi (positive_hessian hc hd x) hh
  have hI := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hD hj hin
    (fun _ => A.det)).mp (integrableOn_const ((measure_mono hsub).trans_lt hm).ne)
  have heq := integral_image_eq_integral_abs_det_fderiv_smul volume hD hj hin (fun _ => A.det)
  rw [hf] at hI heq
  refine ⟨(integrableOn_congr_set_ae he).mpr hI,
    fun x => factor_nonneg hA (positive_hessian hc hd x) hh,?_⟩
  rw [Measure.restrict_congr_set he,← heq,setIntegral_const,smul_eq_mul]
  have hb := measureReal_mono hsub hm.ne
  rw [Measure.addHaar_real_closedBall' volume _ (by positivity),finrank_euclideanSpace,
    Fintype.card_fin] at hb
  exact mul_le_mul_of_nonneg_right hb (positive_det hA.toLinearMap)

end Dar.Gibbs
