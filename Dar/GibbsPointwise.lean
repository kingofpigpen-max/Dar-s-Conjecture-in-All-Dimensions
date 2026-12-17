module

public import Dar.GibbsVelocity
public import Dar.GibbsHomotopy
public import Dar.GibbsWindow

@[expose] public section

/-!
# Pointwise bounds for the regularized form and its homotopy

The energy inequality is imposed on decomposable vectors. It is
preserved under precomposition by the normalized differential at an
endpoint, and by insertion of the velocity on a segment.
-/

open Set Metric Module exteriorPower MeasureTheory
open scoped RealInnerProductSpace

namespace Dar.Gibbs
open Competitor

noncomputable section

variable {n k : ℕ} {F : E n → ℝ} {h s : ℝ} {z y : E n}
  {α : E n → E n [⋀^Fin k]→L[ℝ] ℝ} {g : E n → ℝ}

private theorem norm_smul_map {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (c : ℝ) (D : V →ₗ[ℝ] V) :
    ‖(c • D).toContinuousLinearMap‖ = ‖c‖ * ‖D.toContinuousLinearMap‖ := by
  rw [map_smul,norm_smul]

def EnergyAt (F : E n → ℝ) (α : E n → E n [⋀^Fin k]→L[ℝ] ℝ) (g : E n → ℝ) (x : E n) :=
  ∀ w : Fin k → E n, (α x w)^2 ≤
    g x * ‖ιMulti ℝ k (root (fderiv ℝ (gradient F) x) ∘ w)‖^2

def segmentFactor (F : E n → ℝ) (h s : ℝ) (y z : E n) :=
  factor (axis F h (gradient F y)) (fderiv ℝ (gradient F) (mix F h s y z)) (h/s)

def flow (F : E n → ℝ) (h : ℝ) (z : E n) := T F h z ∘ gradient F

def sweep (F : E n → ℝ) (h s : ℝ)
    (α : E n → E n [⋀^Fin (k+1)]→L[ℝ] ℝ) (w : Fin k → E n) (y z : E n) :=
  α (mix F h s y z)
    (Fin.cons (flow F h z y-y) (linearPart (flow F h z) s y ∘ w))

def endpoint (F : E n → ℝ) (h : ℝ)
    (α : E n → E n [⋀^Fin k]→L[ℝ] ℝ) (w : Fin k → E n) (y z : E n) :=
  α (flow F h z y)
    (fderiv ℝ (T F h z) (gradient F y) ∘ root (fderiv ℝ (gradient F) y) ∘ w)

def speedConst (H : Potential F) (w : Fin k → E n) :=
  velocityConst w (max 1 H.lip.choose) (smallRadius n + width n)

theorem speedConst_nonneg (H : Potential F) (w : Fin k → E n) :
    0 ≤ speedConst H w := velocityConst_nonneg w (le_max_left _ _) _

namespace Potential

variable [NeZero n] (H : Potential F) (hh : 0 < h)
include H hh

theorem segmentFactor_nonneg (hs : 0 < s) (y z : E n) : 0 ≤ segmentFactor F h s y z :=
  factor_nonneg (H.axis_pos hh _) (positive_hessian H.convex H.diff _) (div_pos hh hs)

theorem flow_deriv (z : E n) (hd : DifferentiableAt ℝ (gradient F) y) :
    fderiv ℝ (flow F h z) y =
      (fderiv ℝ (T F h z) (gradient F y)).comp (fderiv ℝ (gradient F) y) :=
  fderiv_comp y (((H.smooth_T hh z).differentiable (by simp)) _) hd

theorem flow_velocity (hz : ‖z‖ ≤ smallRadius n) (y : E n) :
    ∃ v : E n, ‖v‖ ≤ smallRadius n + width n ∧
      flow F h z y - y = axis F h (gradient F y) v := by
  let u := gradient F y
  let v := (axis F h u).inverse (y - center F h u)
  have hu := H.normalized hh (H.minimizes y)
  refine ⟨z-v,(norm_sub_le _ _).trans (add_le_add hz (hu.unit_bound y
    (hu.zero.trans_le zero_le_one))),?_⟩
  have he : axis F h u v = y - center F h u :=
    ((H.axis_inv hh u).inverse_apply_eq.mp rfl).symm
  change center F h u + axis F h u z - y = axis F h u (z-v)
  rw [map_sub,he]
  abel

set_option maxHeartbeats 800000 in
theorem sweep_bound {α : E n → E n [⋀^Fin (k+1)]→L[ℝ] ℝ} (w : Fin k → E n)
    (hz : ‖z‖ ≤ smallRadius n) (hs : 0 < s) (hs' : s ≤ 1)
    (hd : DifferentiableAt ℝ (gradient F) y)
    (hg : 0 ≤ g (mix F h s y z)) (ha : EnergyAt F α g (mix F h s y z)) :
    (sweep F h s α w y z)^2 ≤
      g (mix F h s y z) * (speedConst H w * (h/s) * segmentFactor F h s y z * charge F h y) := by
  let u := gradient F y
  let S := fderiv ℝ (gradient F) y
  let R := fderiv ℝ (gradient F) (mix F h s y z)
  let D := linearPart (flow F h z) s y
  obtain ⟨v,hv,he⟩ := H.flow_velocity hh hz y
  obtain ⟨M,hm,-,hme⟩ := H.derivative_T hh u z hz
  have hd' (x : E n) : D x = (1-s) • x + (h/s)⁻¹ • axis F h u (M (axis F h u (S x))) := by
    unfold D linearPart
    rw [H.flow_deriv hh z hd]
    change (1-s) • x + s • fderiv ℝ (T F h z) u (S x) = _
    rw [hme,_root_.smul_apply,smul_smul,inv_div,div_eq_mul_inv]
    rfl
  have hb (x : E n) : ‖fderiv ℝ (gradient F) x‖ ≤ max 1 (H.lip.choose : ℝ) :=
    (norm_fderiv_le_of_lipschitz ℝ H.lip.choose_spec).trans (le_max_right _ _)
  refine (ha _).trans (mul_le_mul_of_nonneg_left ?_ hg)
  rw [he]
  exact velocity_bound (H.axis_pos hh _) (positive_hessian H.convex H.diff _)
    (positive_hessian H.convex H.diff _) (le_max_left _ _) (hb _) (hb _) hh
      (le_div_iff₀ hs |>.mpr (mul_le_of_le_one_right hh.le hs')) hs.le hs' hm hd' hv w

set_option maxHeartbeats 800000 in
theorem endpoint_bound (w : Fin k → E n) (hz : ‖z‖ ≤ smallRadius n)
    (hg : 0 ≤ g (flow F h z y)) (ha : EnergyAt F α g (flow F h z y)) :
    (endpoint F h α w y z)^2 ≤
      g (flow F h z y) *
        (2^(2*k) * ‖ιMulti ℝ k w‖^2 * segmentFactor F h 1 y z * charge F h y) := by
  let u := gradient F y
  let S := fderiv ℝ (gradient F) y
  let R := fderiv ℝ (gradient F) (flow F h z y)
  let A := axis F h u
  have hS : S.IsPositive := positive_hessian H.convex H.diff _
  have hR : R.IsPositive := positive_hessian H.convex H.diff _
  have hA := H.axis_pos hh u
  obtain ⟨M,hm,-,hme⟩ := H.derivative_T hh u z hz
  let D := (root R).comp ((fderiv ℝ (T F h z) u).comp (root S))
  have he : D.toLinearMap = h⁻¹ •
      (PowerGap.root hR.toLinearMap ∘ₗ A.toLinearMap ∘ₗ M.toLinearMap ∘ₗ
      A.toLinearMap ∘ₗ PowerGap.root hS.toLinearMap) := by
    ext x : 1
    change root R (fderiv ℝ (T F h z) u (root S x)) = _
    rw [hme,_root_.smul_apply,map_smul,root,dite_eq_left hR,root,dite_eq_left hS]
    rfl
  have hd : ‖(exteriorPower.map k D.toLinearMap).toContinuousLinearMap‖^2 ≤
      2^(2*k) * factor A R h * factor A S h := by
    have hm' : ‖M.toLinearMap.toContinuousLinearMap‖ ≤ 2 := hm
    have hw := Wedge.norm_sq_two hR.toLinearMap hA.toLinearMap hA.toLinearMap
      hS.toLinearMap hh hm' k
    rw [he,Wedge.scale_map,norm_smul_map,Real.norm_of_nonneg (by positivity),mul_pow]
    refine (mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans_eq ?_
    unfold factor A
    rw [mul_pow,pow_mul 2,pow_mul h,inv_pow,inv_pow,← pow_mul,← pow_mul h,
      Nat.mul_comm k 2]
    field_simp
  refine (ha _).trans (mul_le_mul_of_nonneg_left ?_ hg)
  have ht := (blade_op_bound D w).trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
  refine ht.trans_eq ?_
  have hq : segmentFactor F h 1 y z = factor A R h := by
    rw [segmentFactor,mix_one,div_one]; rfl
  rw [hq]
  change (2:ℝ)^(2*k) * factor A R h * factor A S h * _ =
    (2:ℝ)^(2*k) * _ * factor A R h * factor A S h
  ring

end Potential
end
end Dar.Gibbs
