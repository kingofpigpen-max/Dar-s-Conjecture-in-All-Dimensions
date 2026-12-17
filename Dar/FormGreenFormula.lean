module

public import Dar.FormGreenTrace

@[expose] public section

/-!
# Weighted Green formula in a projective chart

The derivative of the boundary form is the sum of the pairings
with the differential and with the trace. The latter appears with a
plus sign since the formal adjoint of the differential is the
negative trace. The formula uses the same density for both degrees.
-/

open TauCeti Module Filter ContinuousLinearMap
open scoped RealInnerProductSpace Topology

namespace Dar.Forms.Projective

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n k : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ V)
  {F H : V → ℝ} {β : V → Form V k} {α : V → Form V (k+1)} {x : V} {A : V →L[ℝ] V}

def chartPair (F H : V → ℝ) (u v : Form V k) (x : V) : ℝ :=
  weightedPair b (tensor F H x) u v / density (n+1) F x

theorem chartPair_hessian (hx : F x ≠ 0) (H : V → ℝ) (u v : Form V k) :
    chartPair b F H u v x = F x ^ (k+1) * weightedPair b (hessian H x) u v := by
  rw [chartPair,tensor_hessian,weightedPair_smul b (inv_ne_zero hx),inv_inv,density,
    inv_pow,div_inv_eq_mul,pow_succ (F x) (n+1),pow_succ (F x) k]
  field_simp

theorem chartPair_frame (hg : ∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫)
    (u v : Form V k) :
    chartPair b F H u v x = chartWeight b F H x *
      alternatingFormInner V k (u.compContinuousLinearMap A) (v.compContinuousLinearMap A) := by
  rw [chartPair,weightedPair_frame b hg,normalized_iff.mp hg,weightedPair_id,
    chartWeight,div_mul_eq_mul_div]

theorem chartGreen_pull (ha : A.IsInvertible) (hH : ContDiffAt ℝ 2 H (A x)) :
    chartGreen b (F ∘ A) (H ∘ A) (pull A β) (pull A α) x =
      (components b A).det • pull A (chartGreen b F H β α) x := by
  rw [chartGreen,tensor_pull A hH]
  exact greenForm_pull b (tensor F H (A x)) (β (A x)) (α (A x)) ha _

theorem chartGreen_derivative_pull (ha : A.IsInvertible)
    (hF : ContDiffAt ℝ 1 F (A x)) (hx : F (A x) ≠ 0) (hH : ContDiffAt ℝ 3 H (A x))
    (hi : (tensor F H (A x)).IsInvertible)
    (hβ : ContDiffAt ℝ 1 β (A x)) (hα : ContDiffAt ℝ 1 α (A x)) :
    extDeriv (chartGreen b (F ∘ A) (H ∘ A) (pull A β) (pull A α)) x =
      (components b A).det ^ 2 • extDeriv (chartGreen b F H β α) (A x) := by
  have he : chartGreen b (F ∘ A) (H ∘ A) (pull A β) (pull A α) =ᶠ[𝓝 x]
      (components b A).det • pull A (chartGreen b F H β α) := by
    filter_upwards [A.continuous.continuousAt.eventually (hH.eventually (by simp))] with y hh
    exact chartGreen_pull b ha (hh.of_le (by norm_num))
  rw [he.extDeriv_eq,extDeriv_fun_smul,
    extDeriv_pull A ((chartGreen_regular b hF hx hH hi hβ hα).differentiableAt (by simp)),
    top_pullback b A,smul_smul,sq]

theorem green_formula [NeZero n] (hF : ContDiffAt ℝ 1 F x) (hx : F x ≠ 0)
    (hH : ContDiffAt ℝ 3 H x) (hg : ∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫)
    (hβ : ContDiffAt ℝ 1 β x) (hα : ContDiffAt ℝ 1 α x) :
    extDeriv (chartGreen b F H β α) x b =
      chartPair b F H (β x) (metricTrace b F H α x) x +
      chartPair b F H (extDeriv β x) (α x) x := by
  have ha := normalized_invertible hg
  obtain ⟨y,rfl⟩ := ha.surjective x
  have hgp : ∀ v w, metric (F ∘ A) (H ∘ A) y v w = ⟪v,w⟫ :=
    fun v w => (metric_pull A (hH.of_le (by norm_num)) F v w).trans (hg v w)
  have h := green_normalized b (hF.comp y A.contDiff.contDiffAt) hx
    (hH.comp y A.contDiff.contDiffAt) hgp (pull_contDiff A hβ) (pull_contDiff A hα)
  rw [chartGreen_derivative_pull b ha hF hx hH (tensor_invertible ha hg) hβ hα,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul,
    extDeriv_pull A (hβ.differentiableAt (by simp))] at h
  simp only [covariant_pull A (hF.differentiableAt (by simp))
    (hα.differentiableAt (by simp))] at h
  rw [show density (n+1) (F ∘ A) y = density (n+1) F (A y) from rfl] at h
  rw [← chartWeight_cancel b hx hg (extDeriv (chartGreen b F H β α) (A y) b),
    h,chartPair_frame b hg,chartPair_frame b hg,metricTrace_frame b hg,mul_add]
  rfl

end

end Dar.Forms.Projective
