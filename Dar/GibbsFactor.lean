module

public import Dar.GibbsRoot
public import Dar.RollingShape
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

/-!
# The differential of the gradient in covariance coordinates

A convex differentiable potential has a monotone gradient. The
derivative of the gradient is positive semidefinite wherever it
exists. With the zero convention this also holds at all other points.
-/

open Module Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace ENNReal

namespace Dar.Gibbs
open Competitor

variable {n : ℕ} {F : E n → ℝ} {A : E n →L[ℝ] E n} {h C : ℝ} {S : Set (E n)}

theorem supporting (hc : ConvexOn ℝ univ F) (hd : Differentiable ℝ F) (x y : E n) :
    ⟪gradient F x,y-x⟫ ≤ F y - F x := by
  let g : ℝ →ᵃ[ℝ] E n := AffineMap.lineMap x y
  have h₁ : HasDerivAt g (y-x) 0 := by
    rw [show (g : ℝ → E n) = fun t => t • (y-x)+x from
      funext fun t => AffineMap.lineMap_apply_module' _ _ _]
    simpa only [one_smul] using
      (((hasDerivAt_id' (0:ℝ)).smul_const (y-x)).add_const x)
  have h₂ : HasFDerivAt F (innerSL ℝ (gradient F x)) (g 0) := by
    rw [show g 0 = x from AffineMap.lineMap_apply_zero _ _]
    exact (hd x).hasGradientAt.hasFDerivAt
  have h₃ := h₂.comp_hasDerivAt 0 h₁
  have hh := (hc.comp_affineMap g).le_slope_of_hasDerivAt (mem_univ _) (mem_univ _)
    zero_lt_one h₃
  simpa [g,slope_def_field] using hh

theorem monotone_gradient (hc : ConvexOn ℝ univ F) (hd : Differentiable ℝ F) (x y : E n) :
    0 ≤ ⟪gradient F y - gradient F x,y-x⟫ := by
  have h := supporting hc hd y x
  rw [← neg_sub y x,inner_neg_right] at h
  rw [inner_sub_left]
  linarith only [supporting hc hd x y,h]

theorem positive_hessian (hc : ConvexOn ℝ univ F) (hd : Differentiable ℝ F) (x : E n) :
    (fderiv ℝ (gradient F) x).IsPositive := by
  by_cases he : DifferentiableAt ℝ (gradient F) x
  case neg =>
    rw [fderiv_zero_of_not_differentiableAt he]
    exact ContinuousLinearMap.isPositive_zero
  apply (ContinuousLinearMap.isPositive_iff _).mpr
  constructor
  · let I : E n →L[ℝ] E n →L[ℝ] ℝ := innerSL ℝ
    have h₁ : ∀ᶠ y in 𝓝 x, HasFDerivAt F ((I ∘ gradient F) y) y :=
      Eventually.of_forall fun y => (hd y).hasGradientAt.hasFDerivAt
    have h₂ := I.hasFDerivAt.comp x he.hasFDerivAt
    intro v w
    change ⟪fderiv ℝ (gradient F) x v,w⟫ = ⟪v,fderiv ℝ (gradient F) x w⟫
    rw [real_inner_comm (fderiv ℝ (gradient F) x w) v]
    exact second_derivative_symmetric_of_eventually_of_real h₁ h₂ v w
  · intro v
    have hh : HasDerivAt (fun t : ℝ => x+t • v) v 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
    have h' : HasFDerivAt (gradient F) (fderiv ℝ (gradient F) x) (x+(0:ℝ) • v) := by
      rw [zero_smul,add_zero]; exact he.hasFDerivAt
    have hm := h'.comp_hasDerivAt (f:=fun t : ℝ => x+t • v) _ hh
    have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hm).inner
      (𝕜:=ℝ) (tendsto_const_nhds (x:=v))
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h₀ := monotone_gradient hc hd x (x+t • v)
    rw [add_sub_cancel_left,real_inner_smul_right] at h₀
    simp only [Function.comp_apply,zero_add,zero_smul,add_zero,real_inner_smul_left]
    change t ≠ 0 at ht
    apply nonneg_of_mul_nonneg_left _ (sq_pos_of_ne_zero ht)
    rw [mul_comm,←mul_assoc,sq,mul_assoc t t t⁻¹,mul_inv_cancel₀ ht,mul_one]
    exact h₀

noncomputable def factor (A S : E n →L[ℝ] E n) (h : ℝ) :=
  LinearMap.det (1+h⁻¹ • (A.toLinearMap ∘ₗ S.toLinearMap ∘ₗ A.toLinearMap))

theorem positive_det {M : E n →ₗ[ℝ] E n} (hm : M.IsPositive) : 0 ≤ LinearMap.det M := by
  rw [hm.isSymmetric.det_eq_prod_eigenvalues rfl]
  exact Finset.prod_nonneg fun _ _ => hm.nonneg_eigenvalues rfl _

theorem factor_nonneg {B : E n →L[ℝ] E n} (ha : A.IsPositive) (hb : B.IsPositive)
    (hh : 0 < h) : 0 ≤ factor A B h := by
  have hp := hb.toLinearMap.adjoint_conj A.toLinearMap
  rw [ha.toLinearMap.isSymmetric.adjoint_eq] at hp
  exact positive_det (LinearMap.isPositive_one.add (hp.smul_of_nonneg (inv_nonneg.mpr hh.le)))

end Dar.Gibbs
