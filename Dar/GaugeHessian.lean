module

public import Dar.GaugePotential
public import Dar.RayDifferentiable
public import Dar.RollingShape

@[expose] public section

/-!
# The Hessian of the gauge potential in radial coordinates

At each differentiability point of the Gauss map, the Hessian on
the whole positive ray splits into the radial square and the second
fundamental form divided by the support height. The argument does
not require strict positivity of the principal curvatures.
-/

open Set ConvexBody Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal

namespace Dar.Boundary
open Competitor

variable {n : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {x v w : E n} {s r : ℝ}

private theorem supportGradient_deriv (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) (hx : x ∈ frontier (K : Set (E n)))
    (hd : DifferentiableAt ℝ (gauss Y) x) :
    ∃ T : E n →L[ℝ] E n, HasFDerivAt (supportGradient Y) T x ∧ ∀ v w : E n,
      ⟪(normal K x).val,w⟫ = 0 → ⟪T v,w⟫ = ⟪shape Y x v,w⟫ / ⟪(normal K x).val,x⟫ := by
  have h₀ := frontier_gauss hi hs he hx
  have hp : ⟪gauss Y x,x⟫ ≠ 0 := by rw [h₀]; exact (normal_inner_pos hi hx).ne'
  have ha : DifferentiableAt ℝ (fun z => ⟪gauss Y z,z⟫⁻¹) x :=
    (hd.inner ℝ differentiableAt_id).inv hp
  refine ⟨_,ha.hasFDerivAt.fun_smul hd.hasFDerivAt,fun v w hw => ?_⟩
  rw [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,
    inner_add_left,real_inner_smul_left,real_inner_smul_left]
  simp only [h₀,hw,mul_zero,add_zero,div_eq_inv_mul,shape]

private theorem hessian_decomposition (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) (hx : x ∈ frontier (K : Set (E n)))
    (hd : DifferentiableAt ℝ (gauss Y) x) (hr : 0 < r) :
    ∃ S : E n →L[ℝ] E n, HasFDerivAt (gradient (potential K)) S (r • x) ∧
      S x = ⟪(normal K x).val,x⟫⁻¹ • (normal K x).val ∧
      (∀ v w : E n, ⟪(normal K x).val,v⟫ = 0 → ⟪(normal K x).val,w⟫ = 0 →
        ⟪S v,w⟫ = ⟪shape Y x v,w⟫ / ⟪(normal K x).val,x⟫) := by
  obtain ⟨T,hT,heq⟩ := supportGradient_deriv hi hs he hx hd
  have hx₀ : x ≠ 0 := by
    intro hx'
    rw [hx'] at hx
    exact hx.2 hi
  have ha := smul_ne_zero hr.ne' hx₀
  have hf : HasFDerivAt (supportGradient Y) T (radial K (r • x)) := by
    rw [radial_smul K x hr,radial_fixed hi hx]
    exact hT
  have h := hasFDerivAt_coneLift hi hs he ha hf
  rw [← gradient_potential hi hs he,radial_smul K x hr,radial_fixed hi hx] at h
  refine ⟨_,h,?_,fun v w hv hw => ?_⟩
  · have hc := coneCovector_radial hi ha
    rw [radial_smul K x hr,radial_fixed hi hx] at hc
    rw [_root_.add_apply,ContinuousLinearMap.smulRight_apply,hc,one_smul,
      add_sub_cancel,supportGradient,frontier_gauss hi hs he hx]
  · have hz : coneCovector K (r • x) v = 0 := by
      rw [coneCovector,radial_smul K x hr,radial_fixed hi hx,
        _root_.smul_apply,innerSL_apply_apply,hv,smul_zero]
    rw [_root_.add_apply,ContinuousLinearMap.smulRight_apply,hz,zero_smul,add_zero,heq v w hw]

theorem potential_hessian_ray (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) (hx : x ∈ frontier (K : Set (E n)))
    (hd : DifferentiableAt ℝ (gauss Y) x) (hr : 0 < r) :
    DifferentiableAt ℝ (gradient (potential K)) (r • x) ∧
      fderiv ℝ (gradient (potential K)) (r • x) x =
        ⟪(normal K x).val,x⟫⁻¹ • (normal K x).val ∧
      ∀ (a b : ℝ) (v w : E n), ⟪(normal K x).val,v⟫ = 0 → ⟪(normal K x).val,w⟫ = 0 →
        ⟪fderiv ℝ (gradient (potential K)) (r • x) (a • x+v),b • x+w⟫ =
          a*b + ⟪shape Y x v,w⟫ / ⟪(normal K x).val,x⟫ := by
  obtain ⟨S,hS,hxS,hvw⟩ := hessian_decomposition hi hs he hx hd hr
  rw [hS.fderiv]
  refine ⟨hS.differentiableAt,hxS,fun a b v w hv hw => ?_⟩
  let I : E n →L[ℝ] E n →L[ℝ] ℝ := innerSL ℝ
  have hh : ∀ᶠ y in 𝓝 (r • x), HasFDerivAt (potential K)
      ((I ∘ gradient (potential K)) y) y := by
    rw [gradient_potential hi hs he]
    exact Eventually.of_forall fun y => (hasGradientAt_potential hi hs he y).hasFDerivAt
  have hsymm : ⟪S v,x⟫ = ⟪S x,v⟫ :=
    second_derivative_symmetric_of_eventually_of_real hh (I.hasFDerivAt.comp _ hS) v x
  rw [map_add,map_smul,inner_add_left,inner_add_right,inner_add_right,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,hsymm,hxS,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,hv,hw,hvw v w hv hw,
    inv_mul_cancel₀ (normal_inner_pos hi hx).ne']
  ring

theorem potential_hessian_ae (hn : 2 ≤ n) (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) :
    ∀ᵐ x ∂surf K, ∀ r : ℝ, 0 < r →
      DifferentiableAt ℝ (gradient (potential K)) (r • x) ∧
      fderiv ℝ (gradient (potential K)) (r • x) x =
        ⟪(normal K x).val,x⟫⁻¹ • (normal K x).val ∧
      ∀ (a b : ℝ) (v w : E n), ⟪(normal K x).val,v⟫ = 0 → ⟪(normal K x).val,w⟫ = 0 →
        ⟪fderiv ℝ (gradient (potential K)) (r • x) (a • x+v),b • x+w⟫ =
          a*b + ⟪shape Y x v,w⟫ / ⟪(normal K x).val,x⟫ := by
  have hd : ∀ᵐ x ∂surf K, DifferentiableAt ℝ (gauss Y) x := by
    rw [he] at hi ⊢
    exact gauss_ae_surf hn hs ⟨0,hi⟩
  have hx : ∀ᵐ x ∂surf K, x ∈ frontier (K : Set (E n)) :=
    ae_restrict_mem isClosed_frontier.measurableSet
  filter_upwards [hd,hx] with x hd hx
  exact fun _ hr => potential_hessian_ray hi hs he hx hd hr

end Dar.Boundary
