module

public import Dar.MeanOrder

@[expose] public section

/-!
# Jensen's inequality for the weighted geometric mean

Pointwise integrability of the fields suffices. A countable dense set
of trial decompositions gives joint measurability. The integrable
endpoint bound then permits Fubini for any s-finite measure.
-/

open MeasureTheory Set TopologicalSpace

namespace Dar.GeometricMean

variable {V : Type*} [NormedAddCommGroup V] [SeparableSpace V]
  {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {F G : α → V → ℝ} {p : ℝ}

theorem kernel_prod_integrable (hp : p ∈ Ioo 0 1)
    (hF : ∀ᵐ a ∂μ, Positive (F a) ∧ Continuous (F a))
    (hG : ∀ᵐ a ∂μ, Positive (G a) ∧ Continuous (G a))
    (hiF : ∀ x, Integrable (fun a => F a x) μ) (hiG : ∀ x, Integrable (fun a => G a x) μ)
    (x : V) : Integrable (fun z : α × ℝ => kernel p (F z.1) (G z.1) x z.2)
      (μ.prod (weight p)) := by
  obtain ⟨S,hS,hd⟩ := exists_countable_dense V
  let := hS.to_subtype
  let φ (y : S) (z : α × ℝ) := F z.1 (x-y.1) + z.2⁻¹ * G z.1 y.1
  have hφ (y : S) : AEMeasurable (φ y) (μ.prod (weight p)) :=
    ((hiF (x-y.1)).aemeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).add (measurable_snd.inv.aemeasurable.mul
        ((hiG y.1).aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))
  have hmeas : AEMeasurable (fun z : α × ℝ => z.2^p/z.2 * ⨅ y, φ y z) (μ.prod (weight p)) :=
    (by fun_prop : Measurable (fun z : α × ℝ => z.2^p/z.2)).aemeasurable.mul
      (AEMeasurable.iInf hφ)
  have hf := (Measure.quasiMeasurePreserving_fst (ν := weight p)).ae hF
  have hg := (Measure.quasiMeasurePreserving_fst (ν := weight p)).ae hG
  refine (((hiF x).add (hiG x)).mul_prod (weight_formula hp zero_le_one).1).mono'
    (hmeas.aestronglyMeasurable.congr ?_) ?_
  · filter_upwards [hf,hg] with z hz hz'
    exact congrArg (fun t => z.2^p/z.2*t) (hd.ciInf'
      (f := fun y => F z.1 (x-y) + z.2⁻¹ * G z.1 y)
      ((hz.2.comp (continuous_const.sub continuous_id)).add (continuous_const.mul hz'.2)))
  · filter_upwards [hf,hg,Measure.quasiMeasurePreserving_snd.ae (weight_pos p)]
      with z hz hz' ht
    exact kernel_bound hz.1 hz'.1 ht x

theorem mean_integrable (hp : p ∈ Ioo 0 1)
    (hF : ∀ᵐ a ∂μ, Positive (F a) ∧ Continuous (F a))
    (hG : ∀ᵐ a ∂μ, Positive (G a) ∧ Continuous (G a))
    (hiF : ∀ x, Integrable (fun a => F a x) μ) (hiG : ∀ x, Integrable (fun a => G a x) μ)
    (x : V) : Integrable (fun a => mean p (F a) (G a) x) μ :=
  (kernel_prod_integrable hp hF hG hiF hiG x).integral_prod_left

omit [SeparableSpace V] in
theorem positive_integral (hF : ∀ᵐ a ∂μ, Positive (F a)) :
    Positive (fun x => ∫ a, F a x ∂μ) := by
  refine ⟨fun x => integral_nonneg_of_ae (hF.mono (fun _ ha => ha.nonneg x)),?_⟩
  exact (integral_congr_ae (hF.mono (fun _ ha => ha.zero))).trans (integral_zero _ _)

theorem jensen [SFinite μ] (hp : p ∈ Ioo 0 1)
    (hF : ∀ᵐ a ∂μ, Positive (F a) ∧ Continuous (F a))
    (hG : ∀ᵐ a ∂μ, Positive (G a) ∧ Continuous (G a))
    (hiF : ∀ x, Integrable (fun a => F a x) μ) (hiG : ∀ x, Integrable (fun a => G a x) μ)
    (x : V) : (∫ a, mean p (F a) (G a) x ∂μ) ≤
      mean p (fun y => ∫ a, F a y ∂μ) (fun y => ∫ a, G a y ∂μ) x := by
  have h := kernel_prod_integrable hp hF hG hiF hiG x
  have hf := positive_integral (hF.mono (fun _ ha => ha.1))
  have hg := positive_integral (hG.mono (fun _ ha => ha.1))
  unfold mean
  rw [integral_integral_swap (f := fun a t => kernel p (F a) (G a) x t) h]
  refine integral_mono_ae h.integral_prod_right (kernel_integrable hp hf hg x) ?_
  filter_upwards [weight_pos p,h.prod_left_ae] with t ht hit
  change (∫ a, t^p/t * parallel (F a) (G a) t x ∂μ) ≤ t^p/t * _
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left (le_ciInf (fun y => ?_)) (by positivity)
  rw [← integral_const_mul,← integral_add (hiF (x-y)) ((hiG y).const_mul _)]
  have ht' : 0 < t^p/t := by positivity
  have hi : Integrable (fun a => parallel (F a) (G a) t x) μ := by
    simpa only [kernel,Function.comp_apply,← mul_assoc,inv_mul_cancel₀ ht'.ne',one_mul]
      using hit.const_mul (t^p/t)⁻¹
  refine integral_mono_ae hi ((hiF (x-y)).add ((hiG y).const_mul _)) ?_
  filter_upwards [hF,hG] with a ha ha'
  exact parallel_le ha.1.nonneg ha'.1.nonneg ht x y

end Dar.GeometricMean
