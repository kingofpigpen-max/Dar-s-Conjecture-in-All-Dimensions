module

public import Dar.FormChartFlux

@[expose] public section

/-!
# Constant changes of coordinates in a projective chart

The projective connection, metric, and exterior derivative commute
with pullback. Evaluating a top degree form on a new frame introduces
the determinant of the frame change.
-/

open Module Filter ContinuousLinearMap
open scoped RealInnerProductSpace Topology

namespace Dar.Forms

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n k : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ V)
  (A : V →L[ℝ] V) {x : V} {α : V → Form V k}

theorem top_pullback (ω : Form V (n+1)) :
    ω.compContinuousLinearMap A = (components b A).det • ω := by
  have he (z : Fin (n+1) → V) : ω z = ω b * chartVolume b z := by
    rw [chartVolume_apply]
    exact DFunLike.congr_fun (ω.toAlternatingMap.eq_smul_basis_det b.toBasis) z
  ext z
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul,he (A ∘ z),he z,chartVolume_pullback]
  ring

def pullCLM (k : ℕ) : Form V k →L[ℝ] Form V k :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM A

/-- Pullback by a constant linear coordinate map. -/
def pull (α : V → Form V k) (x : V) : Form V k :=
  (α (A x)).compContinuousLinearMap A

omit [FiniteDimensional ℝ V] in
theorem pull_differentiable (hα : DifferentiableAt ℝ α (A x)) :
    DifferentiableAt ℝ (pull A α) x :=
  (pullCLM A k).differentiableAt.comp x
    (hα.comp x A.differentiableAt)

omit [FiniteDimensional ℝ V] in
theorem pull_contDiff {m : WithTop ℕ∞} (hα : ContDiffAt ℝ m α (A x)) :
    ContDiffAt ℝ m (pull A α) x :=
  (pullCLM A k).contDiff.contDiffAt.comp x
    (hα.comp x A.contDiff.contDiffAt)

omit [FiniteDimensional ℝ V] in
theorem extDeriv_pull (hα : DifferentiableAt ℝ α (A x)) :
    extDeriv (pull A α) x = (extDeriv α (A x)).compContinuousLinearMap A := by
  simpa only [ContinuousLinearMap.fderiv] using!
    extDeriv_pullback (f := A) (r := 2) hα A.contDiff.contDiffAt (by simp)

namespace Projective

variable {F H : V → ℝ}

omit [FiniteDimensional ℝ V] in
theorem rate_pull (hF : DifferentiableAt ℝ F (A x)) (v : V) :
    rate (F ∘ A) x v = rate F (A x) (A v) := by
  rw [rate,fderiv_comp x hF A.differentiableAt,ContinuousLinearMap.fderiv]
  rfl

omit [FiniteDimensional ℝ V] in
theorem metric_pull (hH : ContDiffAt ℝ 2 H (A x)) (F : V → ℝ) (v w : V) :
    metric (F ∘ A) (H ∘ A) x v w = metric F H (A x) (A v) (A w) := by
  have he : fderiv ℝ (H ∘ A) =ᶠ[𝓝 x] fun y => ((fderiv ℝ H ∘ A) y).comp A := by
    filter_upwards [A.continuous.continuousAt.eventually (hH.eventually (by simp))] with y hy
    rw [fderiv_comp y (hy.differentiableAt (by simp)) A.differentiableAt,
      ContinuousLinearMap.fderiv]
    rfl
  have hd : DifferentiableAt ℝ (fderiv ℝ H) (A x) :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [metric,he.fderiv_eq,
    fderiv_clm_comp (hd.comp x A.differentiableAt) (differentiableAt_const A),
    fderiv_comp x hd A.differentiableAt,ContinuousLinearMap.fderiv,
    (hasFDerivAt_const (𝕜 := ℝ) A x).fderiv,comp_zero,zero_add]
  rfl

theorem tensor_pull (hH : ContDiffAt ℝ 2 H (A x)) (F : V → ℝ) :
    tensor (F ∘ A) (H ∘ A) x = (adjoint A).comp ((tensor F H (A x)).comp A) := by
  ext v
  apply ext_inner_right ℝ
  intro w
  rw [tensor_inner,metric_pull A hH,comp_apply,adjoint_inner_left,comp_apply,tensor_inner]

omit [FiniteDimensional ℝ V] in
theorem transport_pull (hF : DifferentiableAt ℝ F (A x)) (v w : V) (t : ℝ) :
    A (transport (F ∘ A) x v t w) = transport F (A x) (A v) t (A w) := by
  simp only [transport,_root_.sub_apply,_root_.smul_apply,id_apply,gamma_apply,
    connection,rate_pull A hF,map_sub,map_smul,map_neg,map_add]

omit [FiniteDimensional ℝ V] in
theorem covariant_pull (hF : DifferentiableAt ℝ F (A x)) (hα : DifferentiableAt ℝ α (A x))
    (v : V) :
    covariant (gamma (F ∘ A)) (pull A α) v x =
      (covariant (gamma F) α (A v) (A x)).compContinuousLinearMap A := by
  have he : valueCurve (F ∘ A) (pull A α) x v =
      (ContinuousAlternatingMap.compContinuousLinearMapCLM A) ∘
        (valueCurve F α (A x) (A v)) := by
    ext t z
    simp only [valueCurve,pull,Function.comp_apply,
      ContinuousAlternatingMap.compContinuousLinearMapCLM_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,map_add,map_smul]
    congr 1
    funext i
    exact transport_pull A hF v (z i) t
  have hd := value_derivative (F ∘ A) (pull_differentiable A hα) v
  rw [he] at hd
  exact hd.unique ((pullCLM A k).hasFDerivAt.comp_hasDerivAt 0
    (value_derivative F hα (A v)))

end Projective

end

end Dar.Forms
