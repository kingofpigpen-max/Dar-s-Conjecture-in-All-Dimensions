module

public import Dar.GibbsFrame

@[expose] public section

/-!
# Vector tests from finitely many scalar tests

The approximation error is estimated before taking the limit in
the smoothing parameter, using a common square-integral bound.
-/

open Set MeasureTheory Filter Module TauCeti exteriorPower ConvexBody
open scoped RealInnerProductSpace Pointwise NNReal ContDiff

namespace Dar.Gibbs
open Competitor Boundary

noncomputable section

variable {n k : ℕ}

set_option maxHeartbeats 800000 in
theorem vector_test {ι : Type} [Fintype ι] {J : Set (E n)} (hj : IsCompact J)
    {X V : E n → Blade n k} (hx : Measurable X) (hv : Measurable V)
    (hi : Integrable (fun y => ‖X y‖^2))
    (b : ι → Blade n k) (f : ι → E n → ℝ) (hf : ∀ i, Continuous (f i))
    (hv' : IntegrableOn (fun y => ‖V y - ∑ i, f i y • b i‖^2) J)
    {δ : ℝ} (hd : 0 < δ)
    (hC : (∫ y, ‖X y‖^2) * (∫ y in J, ‖V y - ∑ i, f i y • b i‖^2) ≤ (δ/2)^2)
    (hc : (∑ i, ‖∫ y in J, f i y * ⟪X y,b i⟫‖) ≤ δ/2) :
    ‖∫ y in J, ⟪X y,V y⟫‖ ≤ δ := by
  let W := fun y => V y - ∑ i, f i y • b i
  let μ := volume.restrict J
  let : IsFiniteMeasure μ := ⟨by simpa [μ] using hj.measure_lt_top⟩
  have hm : Measurable W := hv.sub (Finset.measurable_fun_sum _ fun i _ =>
    (hf i).measurable.smul measurable_const)
  have hx' : Integrable (fun y => ‖X y‖^2) μ := hi.integrableOn
  have ht : MemLp X 2 μ :=
    (memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).mpr hx'
  have hu : MemLp W 2 μ :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hv'
  have hw : Integrable (fun y => ⟪X y,W y⟫) μ :=
    (ht.norm.integrable_mul hu.norm).mono'
      (((show Continuous (fun p : Blade n k × Blade n k => ⟪p.1,p.2⟫) from
        continuous_fst.inner continuous_snd).measurable.comp (hx.prodMk hm)).aestronglyMeasurable) (ae_of_all _ fun _ => norm_inner_le_norm _ _)
  have hb : ‖∫ y in J, ⟪X y,W y⟫‖ ≤ δ/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.norm_eq_abs,sq_abs]
    refine (integral_product_sq hx' hv' (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ fun _ => sq_nonneg _) ?_).trans ?_
    · filter_upwards with y
      rw [← mul_pow,← sq_abs,← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _
    · exact (mul_le_mul_of_nonneg_right (setIntegral_le_integral hi
        (ae_of_all _ fun _ => sq_nonneg _)) (integral_nonneg fun _ => sq_nonneg _)).trans hC
  have hI (i : ι) : Integrable (fun y => f i y * ⟪X y,b i⟫) μ := by
    obtain ⟨A,hA⟩ := hj.exists_bound_of_continuousOn (hf i).continuousOn
    exact ((ht.integrable (by norm_num)).inner_const _).bdd_mul (c:=A)
      (hf i).aestronglyMeasurable ((ae_restrict_mem hj.measurableSet).mono hA)
  have he (y : E n) : ⟪X y,V y⟫ = ⟪X y,W y⟫ + ∑ i, f i y * ⟪X y,b i⟫ := by
    have he (i : ι) : ⟪X y,f i y • b i⟫ = f i y * ⟪X y,b i⟫ := real_inner_smul_right _ _ _
    simp only [W,inner_sub_right,inner_sum,he,sub_add_cancel]
  simp_rw [he]
  rw [integral_add hw (integrable_finsetSum _ (fun i _ => hI i)),
    integral_finsetSum _ (fun i _ => hI i)]
  exact (norm_add_le _ _).trans ((add_le_add hb ((norm_sum_le _ _).trans hc)).trans_eq
    (add_halves δ))

end
end Dar.Gibbs
