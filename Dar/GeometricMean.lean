module

public import Dar.PowerGapRange

@[expose] public section

/-!
# Weighted geometric mean of positive forms

The integrand is a variational infimum, well defined also when both
forms are singular. Its value in common diagonal coordinates gives
the usual weighted geometric mean. The coordinate map may have a
kernel, and no inverse of either form is needed.
-/

open MeasureTheory Set Real
open scoped NNReal

namespace Dar.GeometricMean

variable {V : Type*} [AddCommGroup V] {p t : ℝ} {f g : V → ℝ}

noncomputable def parallel (f g : V → ℝ) (t : ℝ) (x : V) : ℝ :=
  ⨅ y, f (x-y) + t⁻¹ * g y

theorem parallel_nonneg (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (ht : 0 < t) (x : V) : 0 ≤ parallel f g t x :=
  le_ciInf (fun _ => add_nonneg (hf _) (mul_nonneg (inv_pos.mpr ht).le (hg _)))

theorem parallel_le (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (ht : 0 < t) (x y : V) : parallel f g t x ≤ f (x-y) + t⁻¹ * g y :=
  ciInf_le ⟨0, by
    rintro _ ⟨z,rfl⟩
    exact add_nonneg (hf _) (mul_nonneg (inv_pos.mpr ht).le (hg _))⟩ y

/-- Lebesgue measure on the positive half-line with the scalar
normalization for the power function of exponent p. -/
noncomputable def weight (p : ℝ) : Measure ℝ :=
  (Real.toNNReal (∫ t in Ioi (0:ℝ), rpowIntegrand₀₁ p t 1)⁻¹) •
    (volume.restrict (Ioi (0:ℝ)))

instance (p : ℝ) : SigmaFinite (weight p) := by unfold weight; infer_instance

theorem weight_pos (p : ℝ) : ∀ᵐ t ∂weight p, 0 < t :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioi) _

theorem weight_formula (hp : p ∈ Ioo 0 1) {x : ℝ} (hx : 0 ≤ x) :
    Integrable (fun t => rpowIntegrand₀₁ p t x) (weight p) ∧
      x ^ p = ∫ t, rpowIntegrand₀₁ p t x ∂weight p := by
  refine ⟨Integrable.smul_measure_nnreal (integrableOn_rpowIntegrand₀₁_Ioi hp hx),?_⟩
  rw [weight,integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul,Real.coe_toNNReal _
    (inv_nonneg.mpr (integral_rpowIntegrand₀₁_one_pos hp).le)]
  exact rpow_eq_const_mul_integral hp hx

noncomputable def kernel (p : ℝ) (f g : V → ℝ) (x : V) (t : ℝ) : ℝ :=
  t^p / t * parallel f g t x

noncomputable def mean (p : ℝ) (f g : V → ℝ) (x : V) : ℝ :=
  ∫ t, kernel p f g x t ∂weight p

private theorem scalar_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) (x y : ℝ) :
    x^2 * (a*b/(t*a+b)) ≤ (x-y)^2*a + t⁻¹ * (y^2*b) := by
  rcases ha.eq_or_lt with he|ha
  · rw [← he]
    simp only [zero_mul,zero_div,mul_zero,zero_add]
    positivity
  have hp : 0 < t*a+b := by positivity
  field_simp
  linarith only [sq_nonneg (t*a*x-(t*a+b)*y)]

private theorem scalar_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) (x : ℝ) :
    let y := t*a*x/(t*a+b)
    (x-y)^2*a + t⁻¹ * (y^2*b) = x^2 * (a*b/(t*a+b)) := by
  dsimp
  rcases ha.eq_or_lt with he|ha
  · simp [← he]
  have hp : 0 < t*a+b := by positivity
  field_simp
  ring

variable {ι : Type*} [Fintype ι] {a b : ι → ℝ}

theorem parallel_diagonal (ht : 0 < t) (T : V → ι → ℝ) (hs : Function.Surjective T)
    (hT : ∀ x y, T (x-y) = T x - T y) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hf : ∀ x, f x = ∑ i, (T x i)^2*a i) (hg : ∀ x, g x = ∑ i, (T x i)^2*b i) (x : V) :
    parallel f g t x = ∑ i, (T x i)^2 * (a i*b i/(t*a i+b i)) := by
  refine le_antisymm ?_ (le_ciInf (fun y => ?_))
  · obtain ⟨y,hy⟩ := hs (fun i => t*a i*T x i/(t*a i+b i))
    have hf' (z) : 0 ≤ f z := by
      rw [hf]; exact Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (ha i))
    have hg' (z) : 0 ≤ g z := by
      rw [hg]; exact Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (hb i))
    refine (parallel_le hf' hg' ht x y).trans_eq ?_
    rw [hf,hg,hT,hy,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => scalar_eq (ha i) (hb i) ht _)
  · rw [hf,hg,hT,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => scalar_le (ha i) (hb i) ht _ _)

private theorem kernel_scalar {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) (x : ℝ) :
    t^p / t * (x^2 * (a*b/(t*a+b))) = x^2*a * rpowIntegrand₀₁ p t (b/a) := by
  rcases ha.eq_or_lt with he|ha
  · simp [← he]
  have hp : 0 < t*a+b := by positivity
  unfold rpowIntegrand₀₁
  rw [add_div' b t a ha.ne']
  field_simp
  ring

private theorem value_scalar {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : p ∈ Ioo 0 1)
    (x : ℝ) : x^2*a * (b/a)^p = x^2*a^(1-p)*b^p := by
  rcases ha.eq_or_lt with he|ha
  · simp [← he,Real.zero_rpow (sub_pos.mpr hp.2).ne']
  rw [Real.div_rpow hb ha.le,Real.rpow_sub ha,Real.rpow_one]
  ring

theorem diagonal_integral (hp : p ∈ Ioo 0 1) (T : V → ι → ℝ) (hs : Function.Surjective T)
    (ht : ∀ x y, T (x-y) = T x - T y) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hf : ∀ x, f x = ∑ i, (T x i)^2*a i) (hg : ∀ x, g x = ∑ i, (T x i)^2*b i) (x : V) :
    Integrable (kernel p f g x) (weight p) ∧
      mean p f g x = ∑ i, (T x i)^2*(a i)^(1-p)*(b i)^p := by
  let F (i : ι) (t : ℝ) := (T x i)^2*a i * rpowIntegrand₀₁ p t (b i/a i)
  have hF (i) (_ : i ∈ Finset.univ) : Integrable (F i) (weight p) :=
    (weight_formula hp (div_nonneg (hb i) (ha i))).1.const_mul _
  have he : kernel p f g x =ᵐ[weight p] fun t => ∑ i, F i t := by
    filter_upwards [weight_pos p] with t ht'
    rw [kernel,parallel_diagonal ht' T hs ht ha hb hf hg,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => kernel_scalar (ha i) (hb i) ht' _)
  refine ⟨(integrable_finsetSum _ hF).congr he.symm,?_⟩
  rw [mean,integral_congr_ae he,integral_finsetSum _ hF]
  apply Finset.sum_congr rfl
  intro i _
  unfold F
  rw [integral_const_mul,← (weight_formula hp (div_nonneg (hb i) (ha i))).2]
  exact value_scalar (ha i) (hb i) hp _

theorem diagonal (hp : p ∈ Ioo 0 1) (T : V → ι → ℝ) (hs : Function.Surjective T)
    (ht : ∀ x y, T (x-y) = T x - T y) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hf : ∀ x, f x = ∑ i, (T x i)^2*a i) (hg : ∀ x, g x = ∑ i, (T x i)^2*b i) (x : V) :
    mean p f g x = ∑ i, (T x i)^2*(a i)^(1-p)*(b i)^p :=
  (diagonal_integral hp T hs ht ha hb hf hg x).2

end Dar.GeometricMean
