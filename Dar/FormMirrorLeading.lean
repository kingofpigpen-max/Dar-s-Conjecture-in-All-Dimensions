module

public import Dar.FormMirrorSplit

@[expose] public section

/-!
# Pairing the principal parts in a fitted chart
-/

open Module Metric Filter TauCeti Set MeasureTheory TopologicalSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

open Halfspace Vanishing

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] {o : Orientation ℝ W (Fin (n+1+1))}
  {u : sphere (0 : W) 1} {H Z F B : W → ℝ} {t p : ℝ} {e z : Plane n}

namespace Fitted

variable (A : Fitted o u F B t e) (θ : Plane n → ℝ)

omit [FiniteDimensional ℝ W] in
theorem adjoint_symbol (z v : Plane n) (a : Form (Plane n) k) (b : Form (Plane n) (k+1)) :
    A.pairAt k z (pullCLM (A.D.forward z) k a)
      ((pullCLM (A.D.forward z) (k+1) b).curryLeft
        (adjoint (tensor (F ∘ lift o u) (B ∘ lift o u) (A.D.symm z)).inverse
          (adjoint (A.D.forward z) v))) =
      A.formPair (k+1) z (exterior v a) b := by
  let M := tensor (F ∘ lift o u) (B ∘ lift o u) (A.D.symm z)
  let R := A.D.forward z
  let J := |(fderiv ℝ A.D.symm z).det|
  let ρ := (density (n+1) (F ∘ lift o u) (A.D.symm z))⁻¹
  change J * (ρ * weightedPair (basis n) M (a.compContinuousLinearMap R)
      ((b.compContinuousLinearMap R).curryLeft (adjoint M.inverse (adjoint R v)))) =
    J * (ρ * weightedPair (basis n) M ((exterior v a).compContinuousLinearMap R)
      (b.compContinuousLinearMap R))
  rw [exterior_pullback,weighted_exterior_adjoint]

def tracePair (z : Plane n) (a : Form (Plane n) k)
    (b : Plane n → Form (Plane n) (k+1)) :=
  A.pairAt k z (pullCLM (A.D.forward z) k a) (A.traceAt θ b z)

def frozenTrace (z : Plane n) (a : Form (Plane n) k) (b : Form (Plane n) (k+1)) :=
  A.tracePair θ z a (fun _ => b)

omit [FiniteDimensional ℝ W] in
theorem tracePair_split (hz : z ∈ A.D.target) (hθ : ContDiffAt ℝ ∞ θ z)
    (a : Form (Plane n) k) {b : Plane n → Form (Plane n) (k+1)} (hb : DifferentiableAt ℝ b z) :
    A.tracePair θ z a b = A.frozenTrace θ z a (b z) +
      Patch.dualPart (A.formPair (k+1)) (basis n) z (θ z • a) (fderiv ℝ b z) := by
  rw [tracePair,A.traceAt_split θ hz hθ hb,map_add,map_sum,Patch.dualPart]
  apply congrArg (A.frozenTrace θ z a (b z) + ·)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousAlternatingMap.curryLeft_smul,_root_.smul_apply,map_smul,
    A.adjoint_symbol z,map_smul,map_smul,LinearMap.smul_apply]

def frozenD (z : Plane n) (a : Form (Plane n) k) (b : Form (Plane n) (k+1)) :=
  A.formPair (k+1) z (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Plane n) ℝ
    ((fderiv ℝ θ z).smulRight a)) b

omit [FiniteDimensional ℝ W] in
theorem differential_split (hθ : ContDiffAt ℝ ∞ θ z)
    {a : Plane n → Form (Plane n) k} (ha : DifferentiableAt ℝ a z) (b : Form (Plane n) (k+1)) :
    A.pair z (extDeriv (fun x => θ x • a x) z) b = A.frozenD θ z (a z) b +
      A.pair z (extDeriv a z) (θ z • b) := by
  rw [← formPair_apply,← formPair_apply]
  change A.formPair (k+1) z (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Plane n) ℝ
    (fderiv ℝ (fun x => θ x • a x) z)) b = _
  rw [fderiv_fun_smul (hθ.differentiableAt (by simp)) ha,map_add,map_add,
    LinearMap.add_apply,add_comm,map_smul,map_smul,LinearMap.smul_apply,map_smul]
  rfl

end Fitted

end

end Dar.Forms.Projective.Pole
