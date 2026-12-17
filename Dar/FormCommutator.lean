module

public import Dar.FormConnection
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic

@[expose] public section

/-!
# The projective commutator on a field of alternating forms

The connection in affine coordinates is torsion free, so alternation
of its first derivative gives the ordinary exterior derivative. Its
curvature has rank at most two, giving two exterior products in the
commutator on forms.
-/

open Module ContinuousAlternatingMap
open scoped RealInnerProductSpace

namespace Dar.Forms.Projective

noncomputable section

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Fintype ι] {k : ℕ} {x : V} {F : V → ℝ}

def gamma (F : V → ℝ) (x v : V) : V →L[ℝ] V :=
  -(rate F x v • ContinuousLinearMap.id ℝ V +
    ((F x)⁻¹ • fderiv ℝ F x).smulRight v)

omit [FiniteDimensional ℝ V] in
theorem gamma_apply (F : V → ℝ) (x v w : V) : gamma F x v w = connection F x v w := by
  simp [gamma,connection,rate,div_eq_mul_inv,mul_comm]

omit [FiniteDimensional ℝ V] in
theorem gamma_differentiable (hF : ContDiffAt ℝ 2 F x) (hx : F x ≠ 0) (w : V) :
    DifferentiableAt ℝ (fun a => gamma F a w) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hf := hF.differentiableAt (by simp)
  have hr : DifferentiableAt ℝ (fun a => rate F a w) x := by
    simp only [rate,div_eq_mul_inv]
    exact (hd.clm_apply (differentiableAt_const w)).mul (hf.inv hx)
  have hs := ((ContinuousLinearMap.smulRightL ℝ V V).flip w).differentiableAt.comp x
    ((hf.inv hx).smul hd)
  exact (hr.smul (differentiableAt_const (ContinuousLinearMap.id ℝ V))|>.add hs).neg

omit [FiniteDimensional ℝ V] in
theorem gamma_derivative (hF : ContDiffAt ℝ 2 F x) (hx : F x ≠ 0) (v w z : V) :
    fderiv ℝ (fun a => gamma F a w) x v z =
    deriv (fun t : ℝ => connection F (x + t • v) w z) 0 := by
  have h := (along (gamma_differentiable hF hx w) v).clm_apply (hasDerivAt_const 0 z)
  simp only [_root_.map_zero,add_zero] at h
  simpa only [gamma_apply] using h.deriv.symm

def dualHessian (F H : V → ℝ) (x w : V) : V :=
  (InnerProductSpace.toDual ℝ V).symm ((F x)⁻¹ • fderiv ℝ (fderiv ℝ H) x w)

theorem dualHessian_inner (F H : V → ℝ) (x w z : V) :
    ⟪dualHessian F H x w,z⟫ = metric F H x w z := by
  rw [dualHessian,InnerProductSpace.toDual_symm_apply]
  simp [metric,div_eq_mul_inv,mul_comm]

theorem curvatureMap_eq (hF : ContDiffAt ℝ 2 F x) (hx : F x ≠ 0) (v w : V) :
    curvatureMap (gamma F) v w x =
      (innerSL ℝ (dualHessian F F x w)).smulRight v -
      (innerSL ℝ (dualHessian F F x v)).smulRight w := by
  ext z
  simp only [curvatureMap,_root_.add_apply,_root_.sub_apply,ContinuousLinearMap.comp_apply,
    gamma_derivative hF hx,gamma_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
    dualHessian_inner]
  exact curvature hF hx v w z

theorem action_rank_one (α : Form V (k+1)) (u v : V) :
    action (k+1) α ((innerSL ℝ u).smulRight v) = exterior u (α.curryLeft v) := by
  rw [action,fderivCompContinuousLinearMapCLM_apply,
    fderivCompContinuousLinearMap_eq_alternatizeUncurryFin,
    ContinuousLinearMap.comp_apply,exterior_uncurry]
  apply congrArg (alternatizeUncurryFinCLM ℝ V ℝ)
  apply ContinuousLinearMap.ext
  intro z
  change α.curryLeft (⟪u,z⟫ • v) = ⟪u,z⟫ • α.curryLeft v
  rw [map_smul]

theorem commutator (α : V → Form V (k+1)) (hα : ContDiffAt ℝ 2 α x)
    (hF : ContDiffAt ℝ 2 F x) (hx : F x ≠ 0) (v w : V) :
    second (gamma F) α v w x - second (gamma F) α w v x =
      exterior (dualHessian F F x v) ((α x).curryLeft w) -
      exterior (dualHessian F F x w) ((α x).curryLeft v) := by
  rw [second_commutator (gamma F) α v w hα (gamma_differentiable hF hx)
    (by rw [gamma_apply,gamma_apply,torsion F x v w]),curvatureMap_eq hF hx,
    map_sub,action_rank_one,action_rank_one,neg_sub]

variable (b : OrthonormalBasis ι ℝ V)

theorem symmetric_dual (hF : ContDiffAt ℝ 2 F x) (i j : ι) :
    ⟪b i,dualHessian F F x (b j)⟫ = ⟪b j,dualHessian F F x (b i)⟫ := by
  rw [real_inner_comm,dualHessian_inner,real_inner_comm,dualHessian_inner,symmetric hF]

theorem commutator_contraction (α : V → Form V (k+1)) (hα : ContDiffAt ℝ 2 α x)
    (hF : ContDiffAt ℝ 2 F x) (hx : F x ≠ 0) (i : ι) :
    ∑ j, exterior (b j) (second (gamma F) α (b j) (b i) x -
      second (gamma F) α (b i) (b j) x) =
      (k+1 : ℝ) • exterior (dualHessian F F x (b i)) (α x) := by
  simp_rw [commutator α hα hF hx]
  exact curvature_contraction b (fun j => dualHessian F F x (b j))
    (symmetric_dual b hF) (α x) i

theorem connection_alternation (α : Form V (k+1)) (F : V → ℝ) (x : V) :
    ∑ i, exterior (b i) (action (k+1) α (gamma F x (b i))) = 0 := by
  simp only [action,fderivCompContinuousLinearMapCLM_apply,pullback_derivative b,_root_.map_sum,
    gamma_apply]
  let T := fun i j => exterior (b i) (exterior (b j)
    (α.curryLeft (connection F x (b i) (b j))))
  have he (i j : ι) : T i j = -T j i := by
    unfold T
    rw [torsion F x (b i) (b j),exterior_anticomm]
  have hz : (∑ i, ∑ j, T i j) = -∑ i, ∑ j, T i j := by
    conv_rhs => arg 1; rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => he i j
  ext z
  exact eq_zero_of_neg_eq (DFunLike.congr_fun hz.symm z)

theorem differential_eq (α : V → Form V (k+1)) (F : V → ℝ) (x : V) :
    differential b (fun i => covariant (gamma F) α (b i) x) = extDeriv α x := by
  simp only [differential,covariant,map_sub,Finset.sum_sub_distrib,
    connection_alternation b,sub_zero]
  exact (alternation b (fderiv ℝ α x)).symm

end

end Dar.Forms.Projective
