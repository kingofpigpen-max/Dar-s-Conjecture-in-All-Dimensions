module

public import Dar.GibbsWindow

@[expose] public section

/-!
# The kernel with the order of integration reversed

For a fixed image point x choose one of the ellipsoids covering it.
Every other such ellipsoid is comparable to the chosen one. The
Jacobian estimate in that single frame is then sufficient.
-/

open Module Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace
namespace Dar.Gibbs
open Competitor

noncomputable def reverseBound (n : ℕ) :=
  factorRatio n * (2 * ratio n)^n * (2 * rangeBound n)^n *
    volume.real (closedBall (0:E n) 1)

theorem reverseBound_nonneg (n : ℕ) : 0 ≤ reverseBound n := by
  have := factorRatio_pos n
  have := ratio_pos n
  have := rangeBound_pos n
  unfold reverseBound
  exact mul_nonneg (by positivity) measureReal_nonneg

variable {n : ℕ} {F : E n → ℝ} {h s : ℝ} {x y z : E n}

theorem factor_one_le {A B : E n →L[ℝ] E n} (ha : A.IsPositive) (hb : B.IsPositive)
    (hh : 0 < h) : 1 ≤ factor A B h := by
  have hp := hb.toLinearMap.adjoint_conj A.toLinearMap
  rw [ha.toLinearMap.isSymmetric.adjoint_eq] at hp
  have hq := hp.smul_of_nonneg (inv_nonneg.mpr hh.le)
  have he := Wedge.det_mono LinearMap.isPositive_one (LinearMap.isPositive_one.add hq)
    (fun v => by rw [LinearMap.add_apply,inner_add_left]; exact le_add_of_nonneg_right (hq.2 v))
  rwa [map_one] at he

namespace Potential

variable [NeZero n] (H : Potential F) (hh : 0 < h)
include H hh

theorem charge_one_le (y : E n) : 1 ≤ charge F h y :=
  factor_one_le (H.axis_pos hh _) (positive_hessian H.convex H.diff y) hh

variable (hs : 1/2 ≤ s) (hs' : s ≤ 1)
include hs hs'

theorem window_det (hy : x ∈ window F h s y) (hz : x ∈ window F h s z) :
    (axis F h (gradient F z)).det ≤ (2 * ratio n)^n * jacobianZ F h s y := by
  have ht := H.overlap_det hh (H.window_patch hh hs hs' hz) (H.window_patch hh hs hs' hy)
  apply ht.trans
  rw [jacobianZ,← mul_assoc,← mul_pow]
  have hc := ratio_pos n
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le (by nlinarith) _)
    (H.axis_det hh _).le

private theorem quotient_le (hy : x ∈ window F h s y) (hz : x ∈ window F h s z)
    {b : ℝ} (hb : b ≤ charge F h y) :
    b * (jacobianZ F h s y)⁻¹ ≤
      (factorRatio n * (2 * ratio n)^n / (axis F h (gradient F z)).det) *
        factor (axis F h (gradient F z)) (fderiv ℝ (gradient F) y) h := by
  have hd := H.window_det hh hs hs' hy hz
  have hf := H.overlap_factor hh (H.window_patch hh hs hs' hy) (H.window_patch hh hs hs' hz) y
  have hi := H.jacobianZ_pos hh (show 0 < s by linarith) y
  have hj := H.axis_det hh (gradient F z)
  have hk := factor_nonneg (H.axis_pos hh (gradient F z))
    (positive_hessian H.convex H.diff y) hh
  rw [← div_eq_mul_inv,div_mul_eq_mul_div,div_le_div_iff₀ hi hj]
  exact (mul_le_mul (hb.trans hf) hd hj.le (mul_nonneg (factorRatio_pos n).le hk)).trans_eq
    (by ring)

set_option maxHeartbeats 700000 in
theorem reverse_kernel (x : E n) {J : Set (E n)} (hJ : MeasurableSet J)
    {b : E n → ℝ} (hm : Measurable b) (hp : ∀ y, 0 ≤ b y) (hb : ∀ y, b y ≤ charge F h y) :
    let S := J ∩ {y | x ∈ window F h s y}
    let g := fun y => b y * (jacobianZ F h s y)⁻¹
    IntegrableOn g S ∧ (∫ y in S, g y) ≤ reverseBound n := by
  let S := J ∩ {y | x ∈ window F h s y}
  let g := fun y => b y * (jacobianZ F h s y)⁻¹
  have hs₀ : 0 < s := by linarith
  have hS : MeasurableSet S := hJ.inter ((H.window_graph hh hs₀).preimage
    (measurable_id.prodMk measurable_const))
  change IntegrableOn g S ∧ (∫ y in S, g y) ≤ reverseBound n
  rcases S.eq_empty_or_nonempty with he | ⟨z,hz⟩
  · rw [he,setIntegral_empty]
    exact ⟨integrableOn_empty,reverseBound_nonneg n⟩
  let B := axis F h (gradient F z)
  have hB : 0 < B.det := H.axis_det hh _
  have hc := factorRatio_pos n
  have hr := ratio_pos n
  let c := factorRatio n * (2*ratio n)^n / B.det
  have hc' : 0 < c := by unfold c; positivity
  have hloc (y : E n) (hy : y ∈ S) := H.reverse_image hh
    (H.window_patch hh hs hs' hy.2) (H.window_patch hh hs hs' hz.2)
  obtain ⟨hi,-,hI⟩ := factor_integral H.convex H.diff H.lip
    (H.axis_pos hh (gradient F z)) (H.axis_inv hh _) hh (rangeBound_pos n)
    x (gradient F x) hS (fun y hy => (hloc y hy).1) (fun y hy => (hloc y hy).2)
  let f := fun y => factor B (fderiv ℝ (gradient F) y) h
  have hle (y : E n) (hy : y ∈ S) : g y ≤ c * f y :=
    H.quotient_le hh hs hs' hy.2 hz.2 (hb y)
  have hm' : Measurable g := hm.mul (H.jacobianZ_continuous hh s).measurable.inv
  have hg : IntegrableOn g S := (hi.const_mul c).mono_nonneg hm'.aestronglyMeasurable
    (ae_of_all _ fun y => mul_nonneg (hp y) (inv_nonneg.mpr (H.jacobianZ_pos hh hs₀ y).le))
    ((ae_restrict_mem hS).mono hle)
  refine ⟨hg,(setIntegral_mono_on hg (hi.const_mul c) hS hle).trans ?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left hI hc'.le).trans_eq ?_
  change c * (_ * _ * B.det) = _
  unfold c reverseBound
  rw [mul_comm _ B.det,← mul_assoc,div_mul_cancel₀ _ hB.ne']
  ring

end Potential
end Dar.Gibbs
