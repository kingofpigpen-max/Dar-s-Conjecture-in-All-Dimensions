module

public import Dar.FormFluxVolume

@[expose] public section

/-!
# The projective flux form

The tensor, first covariant derivative, and parallel density determine
a form of codimension one. Its exterior derivative gives the interior
terms of the curvature formula.
-/

open Module Filter TauCeti ContinuousLinearMap
open scoped RealInnerProductSpace Topology

namespace Dar.Forms

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n k : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ V)
  {x : V} {M : V → V →L[ℝ] V}

theorem det_differentiable (hM : DifferentiableAt ℝ M x) :
    DifferentiableAt ℝ (fun y => (components b (M y)).det) x := by
  have h : DifferentiableAt ℝ (fun y => M y ∘ b) x :=
    differentiableAt_pi.mpr fun i => hM.clm_apply (differentiableAt_const (b i))
  have he : (fun y => (components b (M y)).det) = chartVolume b ∘ (fun y => M y ∘ b) := by
    funext y
    simp only [Function.comp_apply,chartVolume_pullback,chartVolume_eval,mul_one]
  rw [he]
  exact (chartVolume b).differentiable.differentiableAt.comp x h

theorem pair_differentiable {φ ψ : V → Form V k} (hM : DifferentiableAt ℝ M x)
    (hi : (M x).IsInvertible) (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    DifferentiableAt ℝ (fun y => weightedPair b (M y) (φ y) (ψ y)) x := by
  have hp := (hφ.hasFDerivAt.continuousAlternatingMapCompContinuousLinearMap
    (hM.hasFDerivAt.clm_inverse_of_completeSpace hi)).differentiableAt
  let E := (alternatingFormEquiv V k).symm.toLinearMap.toContinuousLinearMap
  have hp' := E.hasFDerivAt.comp x hp.hasFDerivAt
  have hψ' := E.hasFDerivAt.comp x hψ.hasFDerivAt
  simp only [weightedPair,alternatingFormInner_apply]
  exact (det_differentiable b hM).mul (hp'.differentiableAt.inner ℝ hψ'.differentiableAt)

theorem exterior_differentiable {φ : V → Form V k} (hφ : DifferentiableAt ℝ φ x) (v : V) :
    DifferentiableAt ℝ (fun y => exterior v (φ y)) x :=
  (exterior (k := k) v).toContinuousLinearMap.differentiableAt.comp x hφ

theorem fluxVector_differentiable {α : V → Form V (k+1)} {D : V → V →ₗ[ℝ] Form V (k+1)}
    (hM : DifferentiableAt ℝ M x) (hi : (M x).IsInvertible) (hα : DifferentiableAt ℝ α x)
    (hD : ∀ v, DifferentiableAt ℝ (fun y => D y v) x) :
    DifferentiableAt ℝ (fun y => fluxVector b (M y) (α y) (D y)) x := by
  unfold fluxVector
  apply DifferentiableAt.fun_sum
  intro j _
  refine DifferentiableAt.smul ?_ (differentiableAt_const (b j))
  unfold weightedFlux
  apply DifferentiableAt.fun_sum
  intro i _
  exact (pair_differentiable b hM hi (exterior_differentiable (hD (b i)) (b j))
      (exterior_differentiable hα (b i))).sub
    (pair_differentiable b hM hi (exterior_differentiable hα (b j))
      (exterior_differentiable (hD (b i)) (b i)))

namespace Projective

variable {F H : V → ℝ} {α : V → Form V (k+1)}

omit [FiniteDimensional ℝ V] in
def covariantLinear (F : V → ℝ) (α : V → Form V k) (x : V) : V →ₗ[ℝ] Form V k where
  toFun v := covariant (gamma F) α v x
  map_add' v w := by
    have h := covariant_linear F α v w x (-1)
    rw [neg_smul,one_smul,sub_neg_eq_add] at h
    exact h.trans (by module)
  map_smul' t v := by
    have hc : covariant (gamma F) α 0 x = 0 := by
      simpa using covariant_linear F α 0 0 x 1
    have h := covariant_linear F α 0 v x (-t)
    rw [neg_smul,sub_neg_eq_add,zero_add,hc] at h
    change _ = t • _
    exact h.trans (by module)

def chartFlux (F H : V → ℝ) (α : V → Form V (k+1)) (x : V) : Form V n :=
  fluxForm b (density (n+1) F x) (tensor F H x) (α x) (covariantLinear F α x)

theorem chartFlux_differentiable (hF : ContDiffAt ℝ 2 F x) (hx : F x ≠ 0)
    (hH : ContDiffAt ℝ 3 H x) (hi : (tensor F H x).IsInvertible)
    (hα : ContDiffAt ℝ 2 α x) :
    DifferentiableAt ℝ (chartFlux b F H α) x := by
  have hM := tensor_differentiable (hF.differentiableAt (by simp)) hx hH
  have hv := fluxVector_differentiable b (D := covariantLinear F α) hM hi
    (hα.differentiableAt (by simp)) (covariant_differentiable hF hx hα)
  have hρ : DifferentiableAt ℝ (fun y => (density (n+1) F y)⁻¹) x := by
    simp only [density,inv_inv]
    exact (hF.differentiableAt (by simp)).pow _
  exact hρ.smul ((chartVolume b).curryLeft.differentiableAt.comp x hv)

theorem represents_chartFlux (hF : ContinuousAt F x) (hx : F x ≠ 0) :
    RepresentsFlux b F H α (chartFlux b F H α) x := by
  intro i
  have hA : (transport F x (b i) 0).IsInvertible := by
    rw [transport_zero]
    exact ⟨.refl ℝ V,rfl⟩
  have hf : ContinuousAt (fun t : ℝ => F (x + t • b i)) 0 :=
    hF.comp_of_eq (line x (b i)).continuousAt (by simp)
  filter_upwards [(transport_derivative F x (b i)).continuousAt.eventually hA.eventually_nhds,
    hf.eventually_ne (y := 0) (by simpa using hx)] with t ha ht
  have hr : density (n+1) F (x+t • b i) ≠ 0 := inv_ne_zero (pow_ne_zero _ ht)
  have hm : metricCurve F H x (b i) t = (adjoint (transport F x (b i) t)).comp
      ((tensor F H (x+t • b i)).comp (transport F x (b i) t)) := by
    ext v
    apply ext_inner_right ℝ
    intro w
    rw [metricCurve_inner,comp_apply,adjoint_inner_left,comp_apply,tensor_inner]
  rw [hm]
  exact fluxForm_change b hr (tensor F H (x+t • b i)) (α (x+t • b i))
    (covariantLinear F α (x+t • b i)) ha i

/-- Local divergence identity evaluated on an orthonormal frame. -/
theorem chartFlux_extDeriv [NeZero n] (hF : ContDiffAt ℝ 2 F x) (hx : F x ≠ 0)
    (hH : ContDiffAt ℝ 3 H x) (hg : ∀ v w, metric F H x v w = ⟪v,w⟫)
    (hα : ContDiffAt ℝ 2 α x) :
    density (n+1) F x * extDeriv (chartFlux b F H α) x b =
      (∑ i, square (covariant (gamma F) α (b i) x)) -
      (square (extDeriv α x) +
        square (cotrace b fun i => covariant (gamma F) α (b i) x)) +
      (k+1 : ℝ) * variation b (fun j => dualHessian F F x (b j)) (α x) := by
  have hi : tensor F H x = .id ℝ V := by
    ext v
    exact ext_inner_right ℝ fun w => (tensor_inner F H x v w).trans (hg v w)
  have hinv : (tensor F H x).IsInvertible := ⟨.refl ℝ V,hi.symm⟩
  exact chart_flux b hF hx hH hg hα (chartFlux_differentiable b hF hx hH hinv hα)
    (represents_chartFlux b hF.continuousAt hx)

end Projective

end

end Dar.Forms
