module

public import Dar.GibbsKernel

@[expose] public section

/-!
# An integral bound on each averaging ellipsoid

The factor s in the spatial radius cancels the dilation s in the
Jacobian. The resulting estimate is uniform all the way to zero.
-/

open Module Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace
namespace Dar.Gibbs
open Competitor

noncomputable def windowSize (n : ℕ) :=
  max (smallRadius n) (height n / (innerSize n / 2))

noncomputable def windowBound (n : ℕ) :=
  (2 * windowSize n)^n * volume.real (closedBall (0:E n) 1)

theorem windowSize_pos (n : ℕ) : 0 < windowSize n :=
  lt_max_of_lt_left (smallRadius_pos n)

theorem windowBound_nonneg (n : ℕ) : 0 ≤ windowBound n :=
  mul_nonneg (pow_nonneg (by have := windowSize_pos n; positivity) _) measureReal_nonneg

variable {n : ℕ} {F : E n → ℝ} {h s : ℝ} {y x : E n}

theorem continuous_factor (h : ℝ) :
    Continuous (fun p : (E n →L[ℝ] E n) × (E n →L[ℝ] E n) => factor p.1 p.2 h) := by
  have hc : Continuous (fun p : (E n →L[ℝ] E n) × (E n →L[ℝ] E n) =>
      (1+h⁻¹ • p.1.comp (p.2.comp p.1)).det) :=
    ContinuousLinearMap.continuous_det.comp (continuous_const.add
      ((continuous_fst.clm_comp (continuous_snd.clm_comp continuous_fst)).const_smul h⁻¹))
  exact hc

theorem measurable_factor (h : ℝ) {a b : E n → E n →L[ℝ] E n} (ha : Measurable a)
    (hb : Measurable b) : Measurable (fun y => factor (a y) (b y) h) :=
  by
    have he := (continuous_factor (n := n) h).measurable.comp (ha.prodMk hb)
    simp only [Function.comp_def] at he
    exact he

namespace Potential

variable [NeZero n] (H : Potential F) (hh : 0 < h)
include H hh

theorem charge_measurable : Measurable (charge F h) := by
  have hc : Measurable (fun y => axis F h (gradient F y)) :=
    ((H.smooth_axis hh).continuous.comp H.lip.choose_spec.continuous).measurable
  exact measurable_factor h (b := fderiv ℝ (gradient F)) hc (measurable_fderiv ℝ (gradient F))

variable (hs : 0 < s) (hs' : s ≤ 1)

include hs in
theorem window_radius (hx : x ∈ window F h s y) :
    ‖(axis F h (gradient F y)).inverse
      (x-((1-s) • y + s • center F h (gradient F y)))‖ ≤ s*windowSize n := by
  obtain ⟨z,hz,rfl⟩ := hx
  rw [mix,T,smul_add,← add_assoc,add_sub_cancel_left,map_smul,
    (H.axis_inv hh _).inverse_apply_eq.mpr rfl,norm_smul,Real.norm_of_nonneg hs.le]
  exact mul_le_mul_of_nonneg_left ((mem_closedBall_zero_iff.mp hz).trans (le_max_left _ _)) hs.le

include hs hs' in
theorem window_gradient (hx : x ∈ window F h s y) :
    ‖axis F h (gradient F y) (gradient F x-gradient F y)‖ ≤ s*windowSize n*(h/s) := by
  obtain ⟨z,hz,rfl⟩ := hx
  have he := H.segment_excess hh (H.minimizes y)
    (H.T_in_zone hh _ (mem_closedBall_zero_iff.mp hz)) hs hs'
  have hi := innerSize_pos n
  have h₀ := height_pos n
  refine (H.patch_gradient hh (H.minimizes y) (by positivity : 0 < s*(innerSize n / 2))
    (by positivity : 0 ≤ s*height n) he).trans ?_
  rw [mul_div_mul_left _ _ hs.ne',mul_assoc,mul_comm s,mul_assoc,div_mul_cancel₀ _ hs.ne']
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le

include hs hs' in
theorem mix_factor (y : E n) :
    let g := fun z => factor (axis F h (gradient F y))
        (fderiv ℝ (gradient F) (mix F h s y z)) (h/s)
    IntegrableOn g (closedBall 0 (smallRadius n)) ∧
      (∫ z in closedBall 0 (smallRadius n), g z) ≤ windowBound n := by
  have hp := windowSize_pos n
  obtain ⟨hi,-,hb⟩ := factor_integral H.convex H.diff H.lip (H.axis_pos hh _)
    (H.axis_inv hh _) (div_pos hh hs) (mul_pos hs hp)
    ((1-s) • y+s • center F h (gradient F y)) (gradient F y)
    (window_measurable F h s y) (fun _ hx => H.window_radius hh hs hx)
    (fun _ hx => H.window_gradient hh hs hs' hx)
  obtain ⟨hI,he⟩ := H.mix_change hh hs y hi
  refine ⟨hI,he.trans_le ?_⟩
  rw [inv_mul_le_iff₀ (H.jacobianZ_pos hh hs y)]
  refine hb.trans_eq ?_
  simp only [windowBound,jacobianZ,mul_pow]
  ring

end Potential
end Dar.Gibbs
