module

public import Dar.FormChartEstimate

@[expose] public section

/-!
# Hessian expression for the chart energy

Removing the projective normalization of the Hessian leaves the
factor `F^(k+1)` for a form of degree `k`. This is the weight in (C1).
-/

open Module TauCeti ContinuousLinearMap
open scoped RealInnerProductSpace

namespace Dar.Forms

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n k : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ V)

omit [FiniteDimensional ℝ V] in
theorem components_smul (s : ℝ) (M : V →L[ℝ] V) :
    components b (s • M) = s • components b M := by
  ext i j
  simp [components,real_inner_smul_right]

omit [FiniteDimensional ℝ V] in
theorem inverse_smul {s : ℝ} (hs : s ≠ 0) (M : V →L[ℝ] V) :
    (s • M).inverse = s⁻¹ • M.inverse := by
  by_cases h : M.IsInvertible
  · apply inverse_eq
    · ext v
      simp only [comp_apply,_root_.smul_apply,map_smul,h.self_apply_inverse,id_apply,
        inv_smul_smul₀ hs]
    · ext v
      simp only [comp_apply,_root_.smul_apply,map_smul,h.inverse_apply_self,id_apply,
        smul_inv_smul₀ hs]
  have hn : ¬ (s • M).IsInvertible := by
    intro hi
    apply h
    apply IsInvertible.of_inverse (g := s • (s • M).inverse)
    · ext v
      rw [comp_apply,_root_.smul_apply,map_smul]
      exact hi.self_apply_inverse v
    · ext v
      rw [comp_apply,_root_.smul_apply]
      simpa only [_root_.smul_apply,map_smul,id_apply] using hi.inverse_apply_self v
  rw [inverse_of_not_isInvertible hn,inverse_of_not_isInvertible h,smul_zero]

omit [FiniteDimensional ℝ V] in
theorem pull_smul (s : ℝ) (M : V →L[ℝ] V) (φ : Form V k) :
    φ.compContinuousLinearMap (s • M) = s ^ k • φ.compContinuousLinearMap M := by
  ext z
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using!
    φ.map_smul_univ (fun _ => s) (M ∘ z)

theorem weightedPair_smul {s : ℝ} (hs : s ≠ 0)
    (M : V →L[ℝ] V) (φ ψ : Form V k) :
    weightedPair b (s • M) φ ψ =
      s ^ (n+1) * ((s⁻¹) ^ k * weightedPair b M φ ψ) := by
  rw [weightedPair,components_smul,Matrix.det_smul,Fintype.card_fin,
    inverse_smul hs,pull_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,weightedPair]
  ring

namespace Projective

variable {F : V → ℝ} {x : V}

/-- The unscaled Hessian, viewed as a linear operator. -/
def hessian (H : V → ℝ) (x : V) : V →L[ℝ] V := tensor (fun _ => 1) H x

theorem tensor_hessian (F H : V → ℝ) (x : V) :
    tensor F H x = (F x)⁻¹ • hessian H x := by
  ext v
  apply ext_inner_right ℝ
  intro w
  rw [_root_.smul_apply,real_inner_smul_left,hessian,tensor_inner,tensor_inner]
  simp only [metric,div_eq_mul_inv,inv_one,one_mul,mul_comm]

theorem chartEnergy_hessian (hx : F x ≠ 0) (H : V → ℝ) (φ : Form V k) :
    chartEnergy b F H φ x = F x ^ (k+1) * weightedPair b (hessian H x) φ φ := by
  rw [chartEnergy,tensor_hessian,weightedPair_smul b (inv_ne_zero hx),inv_inv,density,
    inv_pow,div_inv_eq_mul,pow_succ (F x) (n+1),pow_succ (F x) k]
  field_simp

theorem chartEstimate_hessian [NeZero n] {H : V → ℝ} {A : V →L[ℝ] V}
    {α : V → Form V (k+1)} (hF : ContDiffAt ℝ 2 F x) (hx : 0 < F x)
    (hH : ContDiffAt ℝ 3 H x) (hg : ∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫)
    (hα : ContDiffAt ℝ 2 α x) :
    (k+1 : ℝ) * deriv (fun t : ℝ => F x ^ (k+2) *
      weightedPair b (hessian (H + t • F) x) (α x) (α x)) 0 ≤
      extDeriv (chartFlux b F H α) x b + chartWeight b F H x * chartError b A F α x := by
  simpa only [chartEnergy_hessian b hx.ne'] using! chart_estimate b hF hx hH hg hα

end Projective

end

end Dar.Forms
