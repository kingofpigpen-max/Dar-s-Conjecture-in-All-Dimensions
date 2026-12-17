module

public import Dar.SmoothSummand

@[expose] public section

/-!
# Shape transport under a smooth Minkowski summand

Away from the core, addition of the supporting point and subtraction
of the same point are inverse maps. Differentiability of the original
Gauss map thus transfers pointwise to the new parallel surface whenever
the displacement has nonsingular derivative.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal
namespace Dar.Boundary.SmoothSummand
open Competitor

variable {n : ℕ} {Y B : ConvexBody (E n)} {x : E n} {u : U n} {s : ℝ}

private noncomputable def front (Y B : ConvexBody (E n)) (x : E n) :=
  x + point B (gauss Y x)

private noncomputable def back (Y B : ConvexBody (E n)) (x : E n) :=
  x - point B (gauss (Y+B) x)

private theorem forward (hb : B.IsC2Plus) (hx : 0 < coreDist Y x) :
    coreDist (Y+B) (front Y B x) = coreDist Y x ∧
      gauss (Y+B) (front Y B x) = gauss Y x := by
  let u : U n := ⟨gauss Y x,mem_sphere_zero_iff_norm.mpr (norm_gauss hx)⟩
  have hm : (u,nearest Y x + point B u.val) ∈ bundle (Y+B) := by
    simpa only [one_smul] using bundle_add_summand (gauss_bundle hx)
      (supporting hb u) (show (0 : ℝ) ≤ 1 by norm_num)
  have he : nearest Y x + point B u.val + coreDist Y x • u.val = front Y B x := by
    rw [add_right_comm]
    exact congrArg (· + point B u.val) (gauss_decomp Y x)
  rw [←he]
  exact ⟨coreDist_ray hm hx.le,gauss_ray hm hx⟩

private theorem backward (hb : B.IsC2Plus) (hx : 0 < coreDist (Y+B) x) :
    gauss Y (back Y B x) = gauss (Y+B) x := by
  let u : U n := ⟨gauss (Y+B) x,mem_sphere_zero_iff_norm.mpr (norm_gauss hx)⟩
  have h : (u,nearest (Y+B) x) ∈ bundle (Y+(1 : ℝ) • B) := by
    rw [one_smul]; exact gauss_bundle hx
  have hm : (u,nearest (Y+B) x - point B u.val) ∈ bundle Y := by
    simpa only [one_smul] using bundle_sub_summand (unique hb) zero_le_one h
  have he : nearest (Y+B) x - point B u.val + coreDist (Y+B) x • u.val = back Y B x := by
    rw [sub_add_eq_add_sub]
    exact congrArg (· - point B u.val) (gauss_decomp (Y+B) x)
  rw [←he]
  exact gauss_ray hm hx

private theorem front_deriv (hb : B.IsC2Plus) (hx : 0 < coreDist Y x)
    (hd : DifferentiableAt ℝ (gauss Y) x) :
    HasFDerivAt (front Y B)
      (ContinuousLinearMap.id ℝ (E n) + (radius B (gauss Y x)).comp (shape Y x)) x := by
  let u : U n := ⟨gauss Y x,mem_sphere_zero_iff_norm.mpr (norm_gauss hx)⟩
  have h : HasFDerivAt (point B) (radius B (gauss Y x)) (gauss Y x) := point_deriv hb u
  exact (hasFDerivAt_id _).fun_add (h.comp x hd.hasFDerivAt)

private theorem differentiable_back (hb : B.IsC2Plus) (hx : 0 < coreDist Y x)
    (hd : DifferentiableAt ℝ (gauss Y) x)
    (hdet : (ContinuousLinearMap.id ℝ (E n) + (radius B (gauss Y x)).comp (shape Y x)).det ≠ 0) :
    DifferentiableAt ℝ (back Y B) (front Y B x) := by
  let T := ContinuousLinearMap.id ℝ (E n) + (radius B (gauss Y x)).comp (shape Y x)
  have hk : T.toLinearMap.ker = ⊥ :=
    of_not_not fun h => hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
  let e := ContinuousLinearEquiv.ofBijective T hk (LinearMap.ker_eq_bot_iff_range_eq_top.mp hk)
  obtain ⟨he,hg⟩ := forward hb hx
  have h₀ : 0 < coreDist (Y+B) (front Y B x) := by rwa [he]
  have hi : back Y B (front Y B x) = x := by rw [back,hg,front,add_sub_cancel_right]
  have hf : HasFDerivAt (front Y B) (e : E n →L[ℝ] E n) (back Y B (front Y B x)) := by
    rw [hi]; exact front_deriv hb hx hd
  have hc : ContinuousAt (back Y B) (front Y B x) := by
    have hp : ContinuousAt (point B) (gauss (Y+B) (front Y B x)) :=
      (point_deriv hb ⟨_,mem_sphere_zero_iff_norm.mpr (norm_gauss h₀)⟩).continuousAt
    exact continuousAt_id.sub (hp.comp (gauss_continuousAt h₀))
  apply (HasFDerivAt.of_local_left_inverse (f' := e) hc hf _).differentiableAt
  filter_upwards [(coreDist_continuous _).continuousAt.eventually_const_lt h₀] with y hy
  rw [front,backward hb hy,back,sub_add_cancel]

theorem transport (hb : B.IsC2Plus) (hs : 0 < s) (hx : (u,x) ∈ bundle (Y+s • unitBall n))
    (hd : DifferentiableAt ℝ (gauss Y) x)
    (hdet : (ContinuousLinearMap.id ℝ (E n) + (radius B u.val).comp (shape Y x)).det ≠ 0) :
    0 < coreDist (Y+B) (x+point B u.val) ∧
    DifferentiableAt ℝ (gauss (Y+B)) (x+point B u.val) ∧
    (shape (Y+B) (x+point B u.val)).comp
      (ContinuousLinearMap.id ℝ (E n) + (radius B u.val).comp (shape Y x)) = shape Y x := by
  have h₀ : 0 < coreDist Y x := by rw [coreDist_eq hs.le hx]; exact hs
  rw [← gauss_eq hs hx] at hdet ⊢
  obtain ⟨he,hg⟩ := forward hb h₀
  have hp : 0 < coreDist (Y+B) (front Y B x) := by rwa [he]
  have hi : back Y B (front Y B x) = x := by rw [back,hg,front,add_sub_cancel_right]
  have hd' : DifferentiableAt ℝ (gauss (Y+B)) (front Y B x) := by
    have h : DifferentiableAt ℝ (gauss Y) (back Y B (front Y B x)) := by rw [hi]; exact hd
    apply (h.comp _ (differentiable_back hb h₀ hd hdet)).congr_of_eventuallyEq
    filter_upwards [(coreDist_continuous _).continuousAt.eventually_const_lt hp] with y hy
    exact (backward hb hy).symm
  refine ⟨hp,hd',?_⟩
  apply (hd'.hasFDerivAt.comp x (front_deriv hb h₀ hd)).unique
  apply hd.hasFDerivAt.congr_of_eventuallyEq
  filter_upwards [(coreDist_continuous _).continuousAt.eventually_const_lt h₀] with y hy
  exact (forward hb hy).2

end Dar.Boundary.SmoothSummand
