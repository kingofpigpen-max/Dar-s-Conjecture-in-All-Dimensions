module

public import Dar.FormCoordinates

@[expose] public section

/-!
# Divergence in an arbitrary coordinate system

For a linear change of coordinates the flux acquires a determinant
in addition to the pullback of the differential form. Thus its exterior
derivative, evaluated on the coordinate basis, changes by the square
of the determinant. The metric can be normalized at the point of
calculation with no restriction on the original coordinates.
-/

open Module Filter ContinuousLinearMap
open scoped RealInnerProductSpace Topology

namespace Dar.Forms

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n k : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ V)
  {A : V →L[ℝ] V} {x : V} {α : V → Form V (k+1)}

theorem fluxVector_pull (ha : A.IsInvertible) (M : V →L[ℝ] V) (φ : Form V (k+1))
    (D D' : V →ₗ[ℝ] Form V (k+1))
    (hd : ∀ v, D' v = (D (A v)).compContinuousLinearMap A) :
    fluxVector b ((adjoint A).comp (M.comp A)) (φ.compContinuousLinearMap A) D' =
      (components b A).det ^ 2 • A.inverse (fluxVector b M φ D) := by
  conv_lhs =>
    unfold fluxVector
    simp only [hd,weightedFlux_change b M φ D ha,mul_smul,← Finset.smul_sum]
  rw [b.sum_repr']

theorem fluxForm_pull (ha : A.IsInvertible) (ρ : ℝ) (M : V →L[ℝ] V)
    (φ : Form V (k+1)) (D D' : V →ₗ[ℝ] Form V (k+1))
    (hd : ∀ v, D' v = (D (A v)).compContinuousLinearMap A) :
    fluxForm b ρ ((adjoint A).comp (M.comp A)) (φ.compContinuousLinearMap A) D' =
      (components b A).det • (fluxForm b ρ M φ D).compContinuousLinearMap A := by
  rw [fluxForm,fluxVector_pull b ha M φ D D' hd,map_smul,fluxForm]
  ext z
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.curryLeft_apply_apply,
    smul_eq_mul]
  have he : Matrix.vecCons (fluxVector b M φ D) (A ∘ z) =
      A ∘ Matrix.vecCons (A.inverse (fluxVector b M φ D)) z := by
    funext j
    cases j using Fin.cases <;> simp [ha.self_apply_inverse]
  rw [he,chartVolume_pullback]
  ring

namespace Projective

variable {F H : V → ℝ}

/-- The transformation rule for the projective flux. -/
theorem chartFlux_pull (ha : A.IsInvertible) (hF : DifferentiableAt ℝ F (A x))
    (hH : ContDiffAt ℝ 2 H (A x)) (hα : DifferentiableAt ℝ α (A x)) :
    chartFlux b (F ∘ A) (H ∘ A) (pull A α) x =
      (components b A).det • pull A (chartFlux b F H α) x := by
  rw [chartFlux,tensor_pull A hH]
  exact fluxForm_pull b ha (density (n+1) F (A x)) (tensor F H (A x))
    (α (A x)) (covariantLinear F α (A x)) (covariantLinear (F ∘ A) (pull A α) x)
      (covariant_pull A hF hα)

theorem chartFlux_derivative_pull (ha : A.IsInvertible)
    (hF : ContDiffAt ℝ 2 F (A x)) (hx : F (A x) ≠ 0) (hH : ContDiffAt ℝ 3 H (A x))
    (hi : (tensor F H (A x)).IsInvertible) (hα : ContDiffAt ℝ 2 α (A x)) :
    extDeriv (chartFlux b (F ∘ A) (H ∘ A) (pull A α)) x =
      (components b A).det ^ 2 • extDeriv (chartFlux b F H α) (A x) := by
  have he : chartFlux b (F ∘ A) (H ∘ A) (pull A α) =ᶠ[𝓝 x]
      (components b A).det • pull A (chartFlux b F H α) := by
    filter_upwards [A.continuous.continuousAt.eventually (hF.eventually (by simp)),
      A.continuous.continuousAt.eventually (hH.eventually (by simp)),
      A.continuous.continuousAt.eventually (hα.eventually (by simp))] with y hf hh hφ
    exact chartFlux_pull b ha (hf.differentiableAt (by simp)) (hh.of_le (by norm_num))
      (hφ.differentiableAt (by simp))
  rw [he.extDeriv_eq,extDeriv_fun_smul,
    extDeriv_pull A (chartFlux_differentiable b hF hx hH hi hα),top_pullback b A,
    smul_smul,sq]

theorem tensor_invertible (ha : A.IsInvertible)
    (hg : ∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫) : (tensor F H x).IsInvertible := by
  have he (v w : V) : ⟪tensor F H x v,A w⟫ = ⟪A.inverse v,w⟫ := by
    rw [← hg (A.inverse v) w,ha.self_apply_inverse,tensor_inner]
  have hi : Function.Injective (tensor F H x) := by
    intro v w hvw
    exact ha.inverse.injective (ext_inner_right ℝ (fun z => by rw [← he,← he,hvw]))
  exact ⟨(LinearEquiv.ofInjectiveEndo (tensor F H x).toLinearMap hi).toContinuousLinearEquiv,rfl⟩

/-- Local identity in a frame orthonormal for the projective metric.
The form on the left is defined on the entire coordinate chart. -/
theorem coordinate_divergence [NeZero n] (ha : A.IsInvertible)
    (hF : ContDiffAt ℝ 2 F x) (hx : F x ≠ 0) (hH : ContDiffAt ℝ 3 H x)
    (hg : ∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫) (hα : ContDiffAt ℝ 2 α x) :
    density (n+1) F x * ((components b A).det ^ 2 * extDeriv (chartFlux b F H α) x b) =
      (∑ i, square ((covariant (gamma F) α (A (b i)) x).compContinuousLinearMap A)) -
      (square ((extDeriv α x).compContinuousLinearMap A) +
        square (cotrace b fun i =>
          (covariant (gamma F) α (A (b i)) x).compContinuousLinearMap A)) +
      (k+1 : ℝ) * variation b (fun j => adjoint A (dualHessian F F x (A (b j))))
        ((α x).compContinuousLinearMap A) := by
  obtain ⟨y,rfl⟩ := ha.surjective x
  have hgp : ∀ v w, metric (F ∘ A) (H ∘ A) y v w = ⟪v,w⟫ :=
    fun v w => (metric_pull A (hH.of_le (by norm_num)) F v w).trans (hg v w)
  have h := chartFlux_extDeriv b (hF.comp y A.contDiff.contDiffAt) hx
    (hH.comp y A.contDiff.contDiffAt) hgp (pull_contDiff A hα)
  have he (v : V) : dualHessian (F ∘ A) (F ∘ A) y v =
      adjoint A (dualHessian F F (A y) (A v)) := by
    apply ext_inner_right ℝ
    intro w
    rw [dualHessian_inner,metric_pull A hF,adjoint_inner_left,dualHessian_inner]
  rw [chartFlux_derivative_pull b ha hF hx hH (tensor_invertible ha hg) hα,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul,
    extDeriv_pull A (hα.differentiableAt (by simp))] at h
  simp only [covariant_pull A (hF.differentiableAt (by simp))
    (hα.differentiableAt (by simp)),he] at h
  exact h

end Projective

end

end Dar.Forms
