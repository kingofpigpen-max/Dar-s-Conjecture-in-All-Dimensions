module

public import Dar.FormChartJacobian
public import Dar.FormLocalCore

@[expose] public section

/-!
# The integral metric in a straightened chart

A covector in the straightened coordinates is pulled back by the
forward differential. In the volume density the factor from the
pole chart cancels, leaving only the inverse change of variables.
-/

open Module Metric Filter TauCeti Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms

open Halfspace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {e z : E} {f : E → ℝ} {N : E → E}

namespace Halfspace.FlatChart

variable (D : FlatChart e f N)

def forward (z : E) : E →L[ℝ] E := fderiv ℝ D.toOpenPartialHomeomorph (D.symm z)

theorem forward_inverse (hz : z ∈ D.target) :
    (D.forward z).comp (fderiv ℝ D.symm z) = ContinuousLinearMap.id ℝ E := by
  have he : D.toOpenPartialHomeomorph ∘ D.symm =ᶠ[𝓝 z] id := by
    filter_upwards [D.open_target.mem_nhds hz] with x hx using D.right_inv hx
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z ((D.smooth _ (D.map_target hz)).differentiableAt (by simp))
    ((D.inverse_smooth hz).differentiableAt (by simp)),fderiv_id] at h
  exact h

theorem inverse_forward (hz : z ∈ D.target) :
    (fderiv ℝ D.symm z).comp (D.forward z) = ContinuousLinearMap.id ℝ E := by
  ext w
  apply (D.regular _ (D.map_target hz)).injective
  exact DFunLike.congr_fun (D.forward_inverse hz) (D.forward z w)

theorem det_ne (hz : z ∈ D.target) : (fderiv ℝ D.symm z).det ≠ 0 := by
  have h : (D.forward z).det * (fderiv ℝ D.symm z).det = 1 := by
    rw [show (D.forward z).det * (fderiv ℝ D.symm z).det =
      ((D.forward z).comp (fderiv ℝ D.symm z)).det from (LinearMap.det_comp _ _).symm,
      D.forward_inverse hz]
    exact LinearMap.det_id
  exact right_ne_zero_of_mul_eq_one h

end Halfspace.FlatChart

namespace Projective.Pole.Fitted

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] {o : Orientation ℝ W (Fin (n+1+1))}
  {u : sphere (0 : W) 1} {F B : W → ℝ} {t : ℝ} {e z : Plane n}
  (A : Fitted o u F B t e) (hF : Defining F) (hB : Support B)

def pair (z : Plane n) (a b : Form (Plane n) k) : ℝ :=
  |(fderiv ℝ A.D.symm z).det| * chartPair (EuclideanSpace.basisFun (Fin (n+1)) ℝ)
    (F ∘ lift o u) (B ∘ lift o u) (a.compContinuousLinearMap (A.D.forward z))
    (b.compContinuousLinearMap (A.D.forward z)) (A.D.symm z)

omit [FiniteDimensional ℝ W] in
theorem pull_forward (hz : z ∈ A.D.target)
    (α : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ k) :
    (parameterPull A.param α z).compContinuousLinearMap (A.D.forward z) =
      parameterPull (ψ o u) α (A.D.symm z) := by
  have he := mpullback_comp_at ((A.D.inverse_smooth hz).contMDiffAt.mdifferentiableAt
    (by simp)) ((smooth_ψ o u _).mdifferentiableAt (by simp)) α
  unfold parameterPull param
  erw [he]
  ext v
  have hv : fderiv ℝ A.D.symm z ∘ A.D.forward z ∘ v = v :=
    funext fun i => DFunLike.congr_fun (A.D.inverse_forward hz) (v i)
  erw [ContinuousAlternatingMap.compContinuousLinearMap_apply,mpullback_apply,mfderiv_eq_fderiv]
  exact congrArg (parameterPull (ψ o u) α (A.D.symm z)) hv

include hF hB in
theorem pair_eq (hz : z ∈ A.D.target)
    (α β : RoughForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ k) :
    A.jac z * fieldPair o F B α β (A.param z) =
      A.pair z (parameterPull A.param α z) (parameterPull A.param β z) := by
  have hm := A.param_mem hz
  have hp : 0 < onSphere F (A.param z) := A.positive _ (A.D.map_target hz)
  rw [fieldPair_local o hF hB hp hm.1,pair,A.pull_forward hz,A.pull_forward hz,
    param,σ_ψ,jac,mul_assoc,inv_mul_cancel_left₀ (pow_ne_zero _ (radius_pos o u _).ne')]
  rfl

omit [FiniteDimensional ℝ W] in
theorem pair_scale (z : Plane n) (a : Form (Plane n) k) (c : ℝ) :
    A.pair z (c • a) (c • a) = c^2 * A.pair z a a := by
  have he : (c • a).compContinuousLinearMap (A.D.forward z) =
      c • a.compContinuousLinearMap (A.D.forward z) := by ext; rfl
  rw [pair,pair,he,chartPair,chartPair,Projective.pair_scale]
  ring

omit [FiniteDimensional ℝ W] in
include hF hB in
theorem pair_pos (hz : z ∈ A.D.target) {a : Form (Plane n) k} (ha : a ≠ 0) :
    0 < A.pair z a a := by
  have hp : 0 < (F ∘ lift o u) (A.D.symm z) := by
    rw [Function.comp_apply,lift_homogeneous o u hF.homogeneous]
    exact mul_pos (radius_pos o u _) (A.positive _ (A.D.map_target hz))
  have hne : a.compContinuousLinearMap (A.D.forward z) ≠ 0 := by
    intro h
    apply ha
    ext v
    have hv : A.D.forward z ∘ fderiv ℝ A.D.symm z ∘ v = v :=
      funext fun i => DFunLike.congr_fun (A.D.forward_inverse hz) (v i)
    have he := DFunLike.congr_fun h (fderiv ℝ A.D.symm z ∘ v)
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,hv] at he
    exact he
  rw [pair,chartPair_hessian _ hp.ne']
  exact mul_pos (abs_pos.mpr (A.D.det_ne hz)) (mul_pos (pow_pos hp _)
    (pair_positive _ (((hB.smooth _ (lift_ne o u _)).of_le (by norm_num)).comp _
      ((lift_smooth o u).contDiffAt.of_le (by norm_num))) (lift_pos o u hB _) hne))

end Projective.Pole.Fitted

end

end Dar.Forms
