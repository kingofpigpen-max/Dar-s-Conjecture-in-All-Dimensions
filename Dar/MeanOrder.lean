module

public import Dar.GeometricMean

@[expose] public section

/-!
# Order properties of the variational geometric mean

The two endpoint decompositions give a single integrable majorant,
even for functions without a positive lower bound on the sphere.
-/

open MeasureTheory Real Set
open scoped RealInnerProductSpace

namespace Dar.GeometricMean

variable {V : Type*} [AddCommGroup V] {p t : ℝ} {f g F G : V → ℝ}

/-- The order hypotheses needed for the integral representation. -/
structure Positive (f : V → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  zero : f 0 = 0

theorem positive_form {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : W →ₗ[ℝ] W} (hA : A.IsPositive) : Positive (fun x => ⟪A x,x⟫) :=
  ⟨hA.inner_nonneg_left, by simp⟩

theorem kernel_bound (hf : Positive f) (hg : Positive g) (ht : 0 < t) (x : V) :
    ‖kernel p f g x t‖ ≤ (f x + g x) * rpowIntegrand₀₁ p t 1 := by
  have h₁ := parallel_le hf.nonneg hg.nonneg ht x 0
  have h₂ := parallel_le hf.nonneg hg.nonneg ht x x
  rw [sub_zero,hg.zero,mul_zero,add_zero] at h₁
  rw [sub_self,hf.zero,zero_add,← div_eq_inv_mul,le_div_iff₀ ht] at h₂
  have h : parallel f g t x ≤ (f x + g x) / (t+1) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith only [h₁,h₂])
  have hn := parallel_nonneg hf.nonneg hg.nonneg ht x
  rw [kernel,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  unfold rpowIntegrand₀₁
  field_simp
  ring

private theorem kernel_measurable (hf : Positive f) (hg : Positive g) (p : ℝ) (x : V) :
    AEMeasurable (kernel p f g x) (weight p) := by
  have h : UpperSemicontinuous (fun r : ℝ => ⨅ y, f (x-y) + max r 0 * g y) := by
    refine upperSemicontinuous_ciInf (f := fun y (r : ℝ) => f (x-y) + max r 0 * g y)
      (fun r => ⟨0,?_⟩) (fun y => Continuous.upperSemicontinuous (by fun_prop))
    rintro _ ⟨y,rfl⟩
    exact add_nonneg (hf.nonneg _) (mul_nonneg (le_max_right _ _) (hg.nonneg _))
  have hm : Measurable (fun t : ℝ => t^p / t *
      (⨅ y, f (x-y) + max t⁻¹ 0 * g y)) :=
    (by fun_prop : Measurable (fun t : ℝ => t^p / t)).mul
      (h.measurable.comp measurable_id.inv)
  refine hm.aemeasurable.congr ?_
  filter_upwards [weight_pos p] with t ht
  rw [max_eq_left (inv_pos.mpr ht).le]
  rfl

theorem kernel_integrable (hp : p ∈ Ioo 0 1) (hf : Positive f) (hg : Positive g) (x : V) :
    Integrable (kernel p f g x) (weight p) :=
  ((weight_formula hp zero_le_one).1.const_mul (f x + g x)).mono'
    (kernel_measurable hf hg p x).aestronglyMeasurable
    ((weight_pos p).mono (fun _ ht => kernel_bound hf hg ht x))

theorem mono (hp : p ∈ Ioo 0 1) (hf : Positive f) (hg : Positive g)
    (hF : Positive F) (hG : Positive G) (h₁ : ∀ y, f y ≤ F y) (h₂ : ∀ y, g y ≤ G y)
    (x : V) : mean p f g x ≤ mean p F G x := by
  refine integral_mono_ae (kernel_integrable hp hf hg x) (kernel_integrable hp hF hG x) ?_
  filter_upwards [weight_pos p] with t ht
  refine mul_le_mul_of_nonneg_left (le_ciInf (fun y => ?_)) (by positivity)
  exact (parallel_le hf.nonneg hg.nonneg ht x y).trans
    (add_le_add (h₁ _) (mul_le_mul_of_nonneg_left (h₂ _) (inv_pos.mpr ht).le))

theorem congruence {W : Type*} [AddCommGroup W]
    (T : W → V) (hs : Function.Surjective T) (ht : ∀ x y, T (x-y) = T x - T y)
    (p : ℝ) (x : W) : mean p (f ∘ T) (g ∘ T) x = mean p f g (T x) := by
  refine integral_congr_ae (Filter.Eventually.of_forall (fun t => ?_))
  rw [kernel,kernel,parallel,parallel,← sInf_range,← sInf_range]
  simp only [Function.comp_apply,ht]
  exact congrArg (fun s : Set ℝ => t^p/t * sInf s)
    (hs.range_comp (fun y => f (T x-y) + t⁻¹*g y))

end Dar.GeometricMean
