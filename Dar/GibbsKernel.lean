module

public import Dar.GibbsOverlap
public import Dar.GibbsMaps

@[expose] public section

/-!
# The averaging kernel in ambient coordinates

For fixed y the change of variables from the averaging parameter z
to the intermediate point on the segment is affine and invertible.
-/

open Module Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace
namespace Dar.Gibbs
open Competitor

variable {n : ℕ}

noncomputable def mix (F : E n → ℝ) (h s : ℝ) (y z : E n) :=
  (1-s) • y + s • T F h z (gradient F y)

noncomputable def charge (F : E n → ℝ) (h : ℝ) (y : E n) :=
  factor (axis F h (gradient F y)) (fderiv ℝ (gradient F) y) h

noncomputable def window (F : E n → ℝ) (h s : ℝ) (y : E n) :=
  mix F h s y '' closedBall 0 (smallRadius n)

noncomputable def jacobianZ (F : E n → ℝ) (h s : ℝ) (y : E n) :=
  s^n * (axis F h (gradient F y)).det

theorem mix_one (F : E n → ℝ) (h : ℝ) (y z : E n) :
    mix F h 1 y z = T F h z (gradient F y) := by
  rw [mix,sub_self,zero_smul,one_smul,zero_add]

variable {F : E n → ℝ} {h s : ℝ} {y x : E n}

theorem mix_deriv (F : E n → ℝ) (h s : ℝ) (y z : E n) :
    HasFDerivAt (mix F h s y) (s • axis F h (gradient F y)) z :=
  (((axis F h (gradient F y)).hasFDerivAt.const_add _).const_smul s).const_add _

theorem window_measurable (F : E n → ℝ) (h s : ℝ) (y : E n) :
    MeasurableSet (window F h s y) :=
  ((isCompact_closedBall _ _).image
    (continuous_iff_continuousAt.mpr (fun z => (mix_deriv F h s y z).continuousAt))).measurableSet

namespace Potential

variable [NeZero n] (H : Potential F) (hh : 0 < h)
include H hh

theorem axis_det (u : E n) : 0 < (axis F h u).det :=
  det_pos (H.axis_pos hh u) (H.axis_inv hh u)

theorem charge_nonneg (y : E n) : 0 ≤ charge F h y :=
  factor_nonneg (H.axis_pos hh _) (positive_hessian H.convex H.diff y) hh

theorem continuous_mix (s : ℝ) :
    Continuous (fun p : E n × E n => mix F h s p.1 p.2) := by
  have hp := H.lip.choose_spec.continuous.comp (continuous_fst (Y := E n))
  exact (continuous_fst.const_smul (1-s)).add (((H.smooth_center hh).continuous.comp hp).add
    (((H.smooth_axis hh).continuous.comp hp).clm_apply continuous_snd) |>.const_smul s)

theorem jacobianZ_continuous (s : ℝ) : Continuous (jacobianZ F h s) :=
  continuous_const.mul (ContinuousLinearMap.continuous_det.comp
    ((H.smooth_axis hh).continuous.comp H.lip.choose_spec.continuous))

variable (hs : 0 < s)
include hs

theorem jacobianZ_pos (y : E n) : 0 < jacobianZ F h s y :=
  mul_pos (pow_pos hs _) (H.axis_det hh _)

theorem mix_injective (y : E n) : Function.Injective (mix F h s y) := by
  intro a b he
  exact (H.axis_inv hh _).injective (add_left_cancel
    (smul_right_injective _ hs.ne' (add_left_cancel he)))

theorem window_graph : MeasurableSet {p : E n × E n | p.2 ∈ window F h s p.1} := by
  let g : E n × E n → E n × E n := fun p => (p.1,mix F h s p.1 p.2)
  have hg : Continuous g := continuous_fst.prodMk (H.continuous_mix hh s)
  have hi : Function.Injective g := by
    rintro ⟨y,z⟩ ⟨y',z'⟩ he
    obtain ⟨rfl,hz⟩ := Prod.mk.inj he
    exact Prod.ext rfl (H.mix_injective hh hs y hz)
  have he : {p : E n × E n | p.2 ∈ window F h s p.1} =
      g '' ((univ : Set (E n)) ×ˢ closedBall 0 (smallRadius n)) := by
    ext p
    constructor
    · rintro ⟨z,hz,he⟩
      exact ⟨(p.1,z),⟨mem_univ _,hz⟩,Prod.ext rfl he⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p.2,hp.2,rfl⟩
  rw [he]
  exact (hg.measurable.measurableEmbedding hi).measurableSet_image'
    (MeasurableSet.univ.prod measurableSet_closedBall)

theorem mix_change (y : E n) {g : E n → ℝ} (hi : IntegrableOn g (window F h s y)) :
    IntegrableOn (fun z => g (mix F h s y z)) (closedBall 0 (smallRadius n)) ∧
    (∫ z in closedBall 0 (smallRadius n), g (mix F h s y z)) =
      (jacobianZ F h s y)⁻¹ * (∫ x in window F h s y, g x) := by
  have hd : ∀ z ∈ closedBall (0:E n) (smallRadius n),
      HasFDerivWithinAt (mix F h s y) (s • axis F h (gradient F y))
        (closedBall 0 (smallRadius n)) z :=
    fun z _ => (mix_deriv F h s y z).hasFDerivWithinAt
  have hinj := (H.mix_injective hh hs y).injOn (s := closedBall 0 (smallRadius n))
  have hi' := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    measurableSet_closedBall hd hinj g).mp hi
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume
    measurableSet_closedBall hd hinj g
  have hdet : |(s • axis F h (gradient F y)).det| = jacobianZ F h s y := by
    change |LinearMap.det (s • (axis F h (gradient F y)).toLinearMap)| = _
    rw [LinearMap.det_smul,finrank_euclideanSpace,Fintype.card_fin]
    exact abs_of_pos (H.jacobianZ_pos hh hs y)
  simp only [hdet,smul_eq_mul] at hi' he
  have hp := H.jacobianZ_pos hh hs y
  refine ⟨?_,?_⟩
  · simpa only [IntegrableOn,← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul] using
      hi'.const_mul ((jacobianZ F h s y)⁻¹)
  rw [window,he,integral_const_mul,inv_mul_cancel_left₀ hp.ne']

omit hs in
theorem window_patch (hs' : 1/2 ≤ s) (hs₁ : s ≤ 1) (hx : x ∈ window F h s y) :
    Patch F h (gradient F y) y x := by
  obtain ⟨z,hz,rfl⟩ := hx
  exact H.segment_patch hh (H.minimizes y)
    (H.T_in_zone hh _ (mem_closedBall_zero_iff.mp hz)) hs' hs₁

end Potential
end Dar.Gibbs
