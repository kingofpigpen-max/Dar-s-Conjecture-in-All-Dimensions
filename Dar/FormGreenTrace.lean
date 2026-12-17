module

public import Dar.FormGreenFrame
public import Dar.FormLevelNormal

@[expose] public section

/-!
# Contraction in arbitrary coordinates

The inverse metric raises the derivative index before contraction.
A normalized frame gives the same result, pulled back to the frame,
as the trace in the error term of the curvature estimate.
-/

open TauCeti Module ContinuousLinearMap
open scoped RealInnerProductSpace

namespace Dar.Forms.Projective

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n k : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ V)
  {F H : V → ℝ} {β : V → Form V k} {α : V → Form V (k+1)} {x : V} {A : V →L[ℝ] V}

theorem normalized_inverse (hg : ∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫) :
    (tensor F H x).inverse = A.comp (adjoint A) := by
  have ha := normalized_invertible hg
  have hi := tensor_invertible ha hg
  ext v
  apply hi.injective
  rw [hi.self_apply_inverse]
  apply (invertible_adjoint ha).injective
  symm
  change ((adjoint A).comp ((tensor F H x).comp A)) (adjoint A v) = _
  rw [normalized_iff.mp hg,id_apply]

theorem inverse_selfadjoint (hg : ∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫) :
    adjoint (tensor F H x).inverse = (tensor F H x).inverse := by
  rw [normalized_inverse hg,adjoint_comp,adjoint_adjoint]

def metricTrace (F H : V → ℝ) (α : V → Form V (k+1)) (x : V) : Form V k :=
  ∑ i, (covariantLinear F α x ((tensor F H x).inverse (b i))).curryLeft (b i)

theorem trace_contract (D : V →ₗ[ℝ] Form V (k+1)) (A : V →L[ℝ] V) :
    (∑ i, (D (A (adjoint A (b i)))).curryLeft (b i)) =
      ∑ j, (D (A (b j))).curryLeft (A (b j)) := by
  have he (j : Fin (n+1)) :
      (D (A (b j))).curryLeft (A (b j)) =
        ∑ i, ⟪b j,adjoint A (b i)⟫ • (D (A (b j))).curryLeft (b i) := by
    simpa only [map_sum,map_smul,adjoint_inner_right,real_inner_comm (A (b j))] using
      congrArg (D (A (b j))).curryLeft (b.sum_repr' (A (b j))).symm
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply ContinuousAlternatingMap.ext
  intro z
  have hv := congrArg (fun v => D (A v) (Matrix.vecCons (b i) z))
    (b.sum_repr' (adjoint A (b i))).symm
  simpa only [map_sum,map_smul,ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.curryLeft_apply_apply] using hv

theorem metricTrace_frame (hg : ∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫)
    (α : V → Form V (k+1)) :
    (metricTrace b F H α x).compContinuousLinearMap A =
      cotrace b (chartFirst b A F α x) := by
  simp only [metricTrace,normalized_inverse hg,comp_apply,trace_contract,cotrace,chartFirst,
    ContinuousAlternatingMap.curryLeft_compContinuousLinearMap]
  ext z
  simp only [ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

theorem chartError_eq (hg : ∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫)
    (α : V → Form V (k+1)) :
    chartWeight b F H x * chartError b A F α x =
      chartEnergy b F H (extDeriv α x) x + chartEnergy b F H (metricTrace b F H α x) x := by
  rw [chartEnergy_frame b hg,chartEnergy_frame b hg,metricTrace_frame b hg,← mul_add]
  rfl

theorem green_normal_zero {f : V → ℝ} (hx : F x ≠ 0)
    (hg : ∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫)
    (ha : (α x).curryLeft (levelNormal H f x) = 0) (β : V → Form V k) :
    fderiv ℝ f x (greenVector b (tensor F H x) (β x) (α x)) = 0 := by
  let u := (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ f x)
  have he : (tensor F H x).inverse u = -(F x) • levelNormal H f x := by
    rw [tensor_hessian,inverse_smul (inv_ne_zero hx),inv_inv,_root_.smul_apply,
      levelNormal,neg_smul,smul_neg,neg_neg]
  rw [← InnerProductSpace.toDual_symm_apply,← green_inner,weighted_exterior_adjoint,
    inverse_selfadjoint hg,he,map_smul,ha,smul_zero,weightedPair,map_zero,mul_zero]

theorem chartGreen_zero {f : V → ℝ} (hx : F x ≠ 0)
    (hg : ∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫)
    (hf : fderiv ℝ f x ≠ 0) (ha : (α x).curryLeft (levelNormal H f x) = 0)
    {z : Fin n → V} (hz : ∀ i, fderiv ℝ f x (z i) = 0) (β : V → Form V k) :
    chartGreen b F H β α x z = 0 := by
  obtain ⟨w,hw⟩ := Function.ne_iff.mp (show (fderiv ℝ f x : V → ℝ) ≠ 0 from by
    intro he
    apply hf
    ext v
    exact congrFun he v)
  rw [chartGreen,greenForm,ContinuousAlternatingMap.smul_apply,
    tangent_volume b hw hz (green_normal_zero b hx hg ha β),smul_zero]

end

end Dar.Forms.Projective
