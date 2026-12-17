module

public import Dar.GibbsEstimate
public import Dar.GibbsSection

@[expose] public section

/-!
# Smooth maps from the centers of the tilted measures

Perturb the mean by a fixed vector in covariance coordinates.
For a uniformly small displacement the derivative still has positive
symmetric part. In particular every map in the family is injective.
-/

open Module Set Filter Topology Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace Dar.Gibbs
open Competitor

variable {n : ℕ} {F : E n → ℝ} {h : ℝ} {z : E n}

noncomputable def T (F : E n → ℝ) (h : ℝ) (z u : E n) :=
  center F h u + axis F h u z

noncomputable def smallRadius (n : ℕ) : ℝ :=
  min (innerSize n / 2) (2 * (n+1 : ℝ) * thirdBound n)⁻¹

theorem smallRadius_pos (n : ℕ) : 0 < smallRadius n := by
  have := innerSize_pos n
  have := thirdBound_pos n
  unfold smallRadius
  positivity

theorem smallRadius_le (n : ℕ) : smallRadius n ≤ innerSize n / 2 := min_le_left _ _

private theorem error_le (hz : ‖z‖ ≤ smallRadius n) : n * thirdBound n * ‖z‖ ≤ 1/2 := by
  have hp := thirdBound_pos n
  have hb : ‖z‖ ≤ (2 * (n+1 : ℝ) * thirdBound n)⁻¹ := hz.trans (min_le_right _ _)
  rw [←one_div,le_div_iff₀ (by positivity)] at hb
  linarith [mul_nonneg hp.le (norm_nonneg z)]

namespace Potential

variable [NeZero n] (H : Potential F) (hh : 0 < h)
include H hh

theorem smooth_axis : ContDiff ℝ ∞ (axis F h) := by
  obtain ⟨_,hc,hl⟩ := H.growth
  exact smooth_root (covariance_smooth H.diff.continuous hh hc hl)
    (covariance_pos H.diff.continuous hh hc hl) (covariance_invertible H.diff.continuous hh hc hl)

theorem smooth_center : ContDiff ℝ ∞ (center F h) := by
  obtain ⟨_,hc,hl⟩ := H.growth
  exact center_smooth H.diff.continuous hh hc hl

theorem smooth_T (z : E n) : ContDiff ℝ ∞ (T F h z) :=
  (H.smooth_center hh).add ((H.smooth_axis hh).clm_apply contDiff_const)

theorem T_in_zone (u : E n) (hz : ‖z‖ ≤ smallRadius n) : T F h z u ∈ zone F h u := by
  change ‖(axis F h u).inverse (center F h u + axis F h u z - center F h u)‖ ≤ _
  rw [add_sub_cancel_left,(H.axis_inv hh u).inverse_apply_eq.mpr rfl]
  exact hz.trans (smallRadius_le n)

theorem derivative_T (u z : E n) (hz : ‖z‖ ≤ smallRadius n) :
    ∃ M : E n →L[ℝ] E n, ‖M‖ ≤ 2 ∧ (∀ x, ‖x‖^2/2 ≤ ⟪M x,x⟫) ∧
      fderiv ℝ (T F h z) u = h⁻¹ • ((axis F h u).comp (M.comp (axis F h u))) := by
  obtain ⟨_,hc,hl⟩ := H.growth
  let A := axis F h u
  let D := fderiv ℝ (axis F h) u
  let N := h • A.inverse.comp ((D.flip z).comp A.inverse)
  have hi : A.IsInvertible := H.axis_inv hh u
  have hinv (x) : A (A.inverse x) = x := (hi.inverse_apply_eq.mp rfl).symm
  have hN (x) : ‖N x‖ ≤ ‖x‖/2 := by
    change ‖h • A.inverse (D (A.inverse x) z)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg hh.le]
    have hd : ‖A.inverse (D (A.inverse x) z)‖ ≤
        n * (h⁻¹ * thirdBound n * ‖A (A.inverse x)‖) * ‖z‖ :=
      root_deriv_bound H.diff.continuous hh hc hl H.convex u (A.inverse x) z
    rw [hinv] at hd
    refine (mul_le_mul_of_nonneg_left hd hh.le).trans ?_
    rw [show h * (n * (h⁻¹ * thirdBound n * ‖x‖) * ‖z‖) =
        n * thirdBound n * ‖z‖ * ‖x‖ by field_simp]
    exact (mul_le_mul_of_nonneg_right (error_le hz) (norm_nonneg x)).trans_eq (by ring)
  refine ⟨ContinuousLinearMap.id ℝ (E n) + N,?_,?_,?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    change ‖x+N x‖ ≤ _
    exact (norm_add_le _ _).trans (by linarith [hN x,norm_nonneg x])
  · intro x
    change ‖x‖^2/2 ≤ ⟪x+N x,x⟫
    have ht := (abs_real_inner_le_norm (N x) x).trans
      (mul_le_mul_of_nonneg_right (hN x) (norm_nonneg x))
    rw [inner_add_left,real_inner_self_eq_norm_sq]
    nlinarith [neg_le_abs ⟪N x,x⟫]
  · have hd := ((H.smooth_axis hh).differentiable (by simp) u).hasFDerivAt
    have hb := ((H.smooth_center hh).differentiable (by simp) u).hasFDerivAt
    have ht := hb.fun_add (hd.clm_apply (hasFDerivAt_const z u))
    unfold T
    rw [ht.fderiv]
    ext x : 1
    change fderiv ℝ (center F h) u x + (A (0:E n) + D x z) =
      h⁻¹ • A (A x + h • A.inverse (D (A.inverse (A x)) z))
    have he : A (A x) = covariance F h u x :=
      DFunLike.congr_fun (root_sq (covariance_pos H.diff.continuous hh hc hl u)) x
    rw [center_deriv H.diff.continuous hh hc hl,map_zero,zero_add,
      hi.inverse_apply_eq.mpr (rfl : A x = _),map_add,he,map_smul,hinv,smul_add,
      inv_smul_smul₀ hh.ne']

theorem strict_T (hz : ‖z‖ ≤ smallRadius n) (x y : E n) (hne : x ≠ y) :
    0 < ⟪T F h z x - T F h z y,x-y⟫ := by
  let g := fun t : ℝ => y + t • (x-y)
  have ht (t : ℝ) : HasDerivAt g (x-y) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (x-y)).const_add y
  have hs : StrictMono (fun t : ℝ => ⟪T F h z (g t),x-y⟫) := by
    apply strictMono_of_deriv_pos
    intro t
    have hd := ((H.smooth_T hh z).differentiable (by simp) (g t)).hasFDerivAt
    have hu := (hd.comp_hasDerivAt t (ht t)).inner ℝ (hasDerivAt_const t (x-y))
    obtain ⟨M,_,hm,he⟩ := H.derivative_T hh (g t) z hz
    simp only [Function.comp_apply] at hu
    rw [hu.deriv,inner_zero_right,zero_add,he,_root_.smul_apply,real_inner_smul_left,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
    apply mul_pos (inv_pos.mpr hh)
    erw [(H.axis_pos hh (g t)).isSymmetric _ (x-y)]
    have hn : axis F h (g t) (x-y) ≠ 0 := fun he =>
      sub_ne_zero.mpr hne ((H.axis_inv hh _).injective (he.trans (map_zero _).symm))
    exact lt_of_lt_of_le (half_pos (sq_pos_of_pos (norm_pos_iff.mpr hn))) (hm _)
  rw [inner_sub_left,sub_pos]
  simpa only [g,zero_smul,add_zero,one_smul,add_sub_cancel] using hs zero_lt_one

end Potential
end Dar.Gibbs
