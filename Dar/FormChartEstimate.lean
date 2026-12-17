module

public import Dar.FormEnergyVariation

@[expose] public section

/-!
# Interior estimate in the projective chart

For every smooth form the first variation of its energy density
is bounded by the exterior derivative of the flux, up to two
nonnegative errors. They are the squared norms of the exterior
derivative and of the covariant trace.
-/

open Module ContinuousLinearMap
open scoped RealInnerProductSpace

namespace Dar.Forms.Projective

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n k : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ V)
  {F H : V → ℝ} {x : V} {A : V →L[ℝ] V} {α : V → Form V (k+1)}

def chartFirst (A : V →L[ℝ] V) (F : V → ℝ) (α : V → Form V (k+1))
    (x : V) (i : Fin (n+1)) : Form V (k+1) :=
  (covariant (gamma F) α (A (b i)) x).compContinuousLinearMap A

def chartError (A : V →L[ℝ] V) (F : V → ℝ) (α : V → Form V (k+1)) (x : V) : ℝ :=
  square ((extDeriv α x).compContinuousLinearMap A) + square (cotrace b (chartFirst b A F α x))

theorem chartError_nonneg : 0 ≤ chartError b A F α x :=
  add_nonneg (square_nonneg _) (square_nonneg _)

theorem chartWeight_cancel (hx : F x ≠ 0)
    (hg : ∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫) (z : ℝ) :
    chartWeight b F H x * (density (n+1) F x * ((components b A).det ^ 2 * z)) = z := by
  have hne : density (n+1) F x ≠ 0 := inv_ne_zero (pow_ne_zero _ hx)
  rw [chartWeight,← mul_assoc,div_mul_cancel₀ _ hne,← mul_assoc,mul_comm _ (_ ^ 2),
    normalized_det b hg,one_mul]

variable [NeZero n]

/-- Identity of densities, with the actual energy and flux functions. -/
theorem chart_identity (hF : ContDiffAt ℝ 2 F x) (hx : F x ≠ 0)
    (hH : ContDiffAt ℝ 3 H x) (hg : ∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫)
    (hα : ContDiffAt ℝ 2 α x) :
    extDeriv (chartFlux b F H α) x b =
      chartWeight b F H x *
        ((∑ i, square (chartFirst b A F α x i)) - chartError b A F α x) +
      (k+1 : ℝ) * deriv (fun t : ℝ => chartEnergy b F (H + t • F) (α x) x) 0 := by
  rw [← chartWeight_cancel b hx hg (extDeriv (chartFlux b F H α) x b),
    coordinate_divergence b (normalized_invertible hg) hF hx hH hg hα,
    (chartEnergy_variation b hF (hH.of_le (by norm_num)) hg (α x)).deriv,mul_add,
    mul_left_comm _ (k+1 : ℝ)]
  rfl

theorem chart_estimate (hF : ContDiffAt ℝ 2 F x) (hx : 0 < F x)
    (hH : ContDiffAt ℝ 3 H x) (hg : ∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫)
    (hα : ContDiffAt ℝ 2 α x) :
    (k+1 : ℝ) * deriv (fun t : ℝ => chartEnergy b F (H + t • F) (α x) x) 0 ≤
      extDeriv (chartFlux b F H α) x b + chartWeight b F H x * chartError b A F α x := by
  rw [chart_identity b hF hx.ne' hH hg hα,mul_sub]
  have h : 0 ≤ ∑ i, square (chartFirst b A F α x i) :=
    Finset.sum_nonneg fun i _ => square_nonneg _
  linarith only [mul_nonneg (chartWeight_pos b hx hg).le h]

theorem chart_estimate_closed (hF : ContDiffAt ℝ 2 F x) (hx : 0 < F x)
    (hH : ContDiffAt ℝ 3 H x) (hg : ∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫)
    (hα : ContDiffAt ℝ 2 α x) (hd : extDeriv α x = 0)
    (hc : cotrace b (chartFirst b A F α x) = 0) :
    (k+1 : ℝ) * deriv (fun t : ℝ => chartEnergy b F (H + t • F) (α x) x) 0 ≤
      extDeriv (chartFlux b F H α) x b := by
  have he : chartError b A F α x = 0 := by
    have hz : (extDeriv α x).compContinuousLinearMap A = 0 := by rw [hd]; rfl
    simp [chartError,hz,hc,square]
  simpa only [he,mul_zero,add_zero] using chart_estimate b hF hx hH hg hα

end

end Dar.Forms.Projective
