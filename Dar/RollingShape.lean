module

public import Dar.RollingRay
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-!
# Shape operator of a parallel body

The ambient derivative of the unit gradient of the distance is symmetric
and positive semidefinite. It annihilates the normal, so its restriction
to the tangent space agrees with the usual shape operator.
-/

open Set ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise NNReal
namespace Dar.Boundary
open Competitor

variable {n : ℕ} {Y : ConvexBody (E n)} {x : E n} {u : U n} {s : ℝ}

theorem shape_symmetric (hx : 0 < coreDist Y x) (hd : DifferentiableAt ℝ (gauss Y) x) :
    (shape Y x).toLinearMap.IsSymmetric := by
  let I : E n →L[ℝ] E n →L[ℝ] ℝ := innerSL ℝ
  have h₁ : ∀ᶠ y in 𝓝 x, HasFDerivAt (coreDist Y) ((I ∘ gauss Y) y) y := by
    filter_upwards [(coreDist_continuous Y).continuousAt.eventually_const_lt hx] with y hy
    exact (coreDist_hasGradientAt hy).hasFDerivAt
  have h₂ := I.hasFDerivAt.comp x hd.hasFDerivAt
  intro v w
  change ⟪shape Y x v,w⟫ = ⟪v,shape Y x w⟫
  rw [real_inner_comm (shape Y x w) v]
  exact second_derivative_symmetric_of_eventually_of_real h₁ h₂ v w

theorem shape_selfAdjoint (hx : 0 < coreDist Y x) (hd : DifferentiableAt ℝ (gauss Y) x) :
    IsSelfAdjoint (shape Y x) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (shape_symmetric hx hd)

theorem gauss_monotone {y : E n} (hx : 0 < coreDist Y x) (hy : 0 < coreDist Y y) :
    0 ≤ ⟪gauss Y y - gauss Y x,y-x⟫ := by
  have h := coreDist_subgradient hy x
  rw [←neg_sub y x,inner_neg_right] at h
  rw [inner_sub_left]
  linarith only [coreDist_subgradient hx y,h]

private theorem gauss_line (hd : DifferentiableAt ℝ (gauss Y) x) (v : E n) :
    HasDerivAt (fun t : ℝ => gauss Y (x+t • v)) (shape Y x v) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have h' : HasFDerivAt (gauss Y) (shape Y x) (x + (0 : ℝ) • v) := by
    rw [zero_smul,add_zero]; exact hd.hasFDerivAt
  exact h'.comp_hasDerivAt (f := fun t : ℝ => x + t • v) _ h

theorem shape_nonneg (hx : 0 < coreDist Y x) (hd : DifferentiableAt ℝ (gauss Y) x)
    (v : E n) : 0 ≤ ⟪shape Y x v,v⟫ := by
  have h := (hasDerivAt_iff_tendsto_slope_zero.mp (gauss_line hd v)).inner
    (𝕜 := ℝ) (tendsto_const_nhds (x := v))
  have ht : Tendsto (fun t : ℝ => x+t • v) (𝓝[≠] 0) (𝓝 x) := by
    simpa only [zero_smul,add_zero] using
      (show Continuous (fun t : ℝ => x+t • v) by fun_prop).continuousWithinAt
        (x := 0) (s := {0}ᶜ) |>.tendsto
  apply ge_of_tendsto h
  filter_upwards [((coreDist_continuous Y).continuousAt.tendsto.comp ht).eventually
    (lt_mem_nhds hx),self_mem_nhdsWithin] with t hy ht
  have h₀ := gauss_monotone hx (y := x+t • v) hy
  rw [add_sub_cancel_left,real_inner_smul_right] at h₀
  simp only [zero_add,zero_smul,add_zero,real_inner_smul_left]
  change t ≠ 0 at ht
  apply nonneg_of_mul_nonneg_left _ (sq_pos_of_ne_zero ht)
  rw [mul_comm,←mul_assoc,sq,mul_assoc t t t⁻¹,mul_inv_cancel₀ ht,mul_one]
  exact h₀

theorem shape_positive (hx : 0 < coreDist Y x) (hd : DifferentiableAt ℝ (gauss Y) x) :
    (shape Y x).IsPositive :=
  (ContinuousLinearMap.isPositive_iff _).mpr ⟨shape_symmetric hx hd,shape_nonneg hx hd⟩

theorem shape_normal (hx : 0 < coreDist Y x) (hd : DifferentiableAt ℝ (gauss Y) x) :
    shape Y x (gauss Y x) = 0 := by
  have h : HasDerivAt (fun t : ℝ => gauss Y (x+t • gauss Y x)) 0 0 := by
    apply (hasDerivAt_const (0 : ℝ) (gauss Y x)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (neg_neg_of_pos hx)] with t ht
    have hpos : 0 < coreDist Y x + t := by linarith
    have h := gauss_ray (gauss_bundle hx) hpos
    change gauss Y (nearest Y x + (coreDist Y x + t) • gauss Y x) = gauss Y x at h
    rw [add_smul,←add_assoc,gauss_decomp] at h
    exact h
  exact (gauss_line hd _).unique h

theorem shape_tangent (hx : 0 < coreDist Y x) (hd : DifferentiableAt ℝ (gauss Y) x)
    (v : E n) : ⟪shape Y x v,gauss Y x⟫ = 0 := by
  change ⟪(shape Y x).toLinearMap v,gauss Y x⟫ = 0
  rw [shape_symmetric hx hd v]
  change ⟪v,shape Y x (gauss Y x)⟫ = 0
  rw [shape_normal hx hd,inner_zero_right]


/-- Principal curvatures at distance s are bounded above by the reciprocal radius. -/
theorem shape_norm_le (hx : 0 < coreDist Y x) (hd : DifferentiableAt ℝ (gauss Y) x) :
    ‖shape Y x‖ ≤ (coreDist Y x)⁻¹ := by
  let f := fun z => z - nearest Y z
  have hf : f = coreDist Y • gauss Y := by
    ext z : 1
    exact (NormedSpace.norm_smul_normalize (z-nearest Y z)).symm
  have h := (coreDist_hasGradientAt hx).hasFDerivAt.smul hd.hasFDerivAt
  have hn : ‖fderiv ℝ f x‖ ≤ 1 :=
    norm_fderiv_le_of_lipschitz ℝ (residual_lipschitz Y)
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_pos.mpr hx).le
  intro v
  rw [inv_mul_eq_div,le_div_iff₀ hx,mul_comm,←Real.norm_of_nonneg hx.le,←norm_smul]
  have h₁ := (fderiv ℝ f x).le_of_opNorm_le hn v
  rw [one_mul,hf,h.fderiv] at h₁
  change ‖coreDist Y x • shape Y x v + ⟪gauss Y x,v⟫ • gauss Y x‖ ≤ ‖v‖ at h₁
  apply le_trans _ h₁
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,shape_tangent hx hd]
  linarith only [sq_nonneg ‖⟪gauss Y x,v⟫ • gauss Y x‖]

end Dar.Boundary
