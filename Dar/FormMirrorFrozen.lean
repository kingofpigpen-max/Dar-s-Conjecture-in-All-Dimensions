module

public import Dar.FormMirrorLeading

@[expose] public section

/-!
# Bilinear expressions for the lower-order terms
-/

open Module Metric Filter TauCeti Set MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {k n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ V)
  (F H : V → ℝ) (M : V → Form V (k+1) →L[ℝ] Form V (k+1))

def frozenCov (x w : V) : Form V (k+1) →L[ℝ] Form V (k+1) :=
  fderiv ℝ M x w - ((action (k+1)).flip (gamma F x w)).comp (M x)

def frozenContraction (x : V) : Form V (k+1) →L[ℝ] Form V k :=
  let C : Form V (k+1) →L[ℝ] V →L[ℝ] Form V k :=
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap
  ∑ i, (C.flip (b i)).comp (frozenCov F M x ((tensor F H x).inverse (b i)))

theorem frozen_apply {x : V} (hm : DifferentiableAt ℝ M x) (a : Form V (k+1)) :
    frozenContraction b F H M x a = metricTrace b F H (fun y => M y a) x := by
  simp only [frozenContraction,metricTrace,_root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = (covariant (gamma F) (fun y => M y a) _ x).curryLeft _
  rw [covariant,fderiv_clm_apply hm (differentiableAt_const _),fderiv_fun_const]
  simp only [_root_.add_apply,comp_apply,Pi.zero_apply,_root_.zero_apply,map_zero,zero_add]
  rfl

namespace Pole.Fitted

open Halfspace

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [Fact (finrank ℝ W = n+1+1)] {o : Orientation ℝ W (Fin (n+1+1))}
  {u : sphere (0 : W) 1} {F B : W → ℝ} {t : ℝ} {e z : Plane n}
  (A : Fitted o u F B t e) (θ : Plane n → ℝ)

def frozenUpper (k : ℕ) (z : Plane n) : Patch.Bilin (Plane n) k (k+1) :=
  let C := frozenContraction (basis n) (F ∘ lift o u) (B ∘ lift o u)
    (A.matrix θ (k+1)) (A.D.symm z)
  ((A.pairAt k z).comp (pullCLM (A.D.forward z) k).toLinearMap).compl₂ C.toLinearMap

theorem frozenUpper_eq (hz : z ∈ A.D.target) (hθ : ContDiffAt ℝ ∞ θ z)
    (a : Form (Plane n) k) (b : Form (Plane n) (k+1)) :
    A.frozenUpper θ k z a b = A.frozenTrace θ z a b := by
  have hm := A.matrix_smooth θ (A.D.map_target hz) (by rw [A.D.right_inv hz]; exact hθ) (k+1)
  exact congrArg (A.pairAt k z (pullCLM (A.D.forward z) k a))
    (frozen_apply (basis n) (F ∘ lift o u) (B ∘ lift o u) (A.matrix θ (k+1))
      (hm.differentiableAt (by simp)) b)

def frozenLower (k : ℕ) (z : Plane n) : Patch.Bilin (Plane n) k (k+1) :=
  let D := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Plane n) ℝ (n := k)
  let C := smulRightL ℝ (Plane n) (Form (Plane n) k) (fderiv ℝ θ z)
  (A.formPair (k+1) z).comp (D.comp C).toLinearMap

theorem frozenLower_eq (z : Plane n) (a : Form (Plane n) k) (b : Form (Plane n) (k+1)) :
    A.frozenLower θ k z a b = A.frozenD θ z a b := rfl

end Pole.Fitted

end

end Dar.Forms.Projective
