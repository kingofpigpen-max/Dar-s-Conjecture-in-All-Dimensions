module

public import Dar.WeightedTrial
public import Dar.GibbsResidual
public import Dar.GibbsInsert

@[expose] public section

/-!
# Uniform residual estimate with an exact Lipschitz factor

The noise integral can be exchanged with the test integral before
invoking the weighted homotopy. The bound does not use the supremum
norm of the input form or the Lipschitz constant of the outer map.
-/

open Set Metric MeasureTheory Filter Module TauCeti exteriorPower
open scoped ContDiff NNReal RealInnerProductSpace

namespace Dar.Gibbs
open Competitor Boundary

noncomputable section

variable {n k : ℕ} {F : E n → ℝ} {h : ℝ} {J D : Set (E n)}
  {P : ℝ≥0} {φ ψ g : E n → ℝ} {α : E n → Form n (k+1)}

namespace Weighted

set_option maxHeartbeats 1000000 in
theorem residual_trial [NeZero n] (H : Potential F) (hh : 0 < h) (ha : Controlled F α g)
    {β : E n → Form n (k+1)} (he : EqOn α β D) (e : Fin (k+2) → E n)
    (hj : IsCompact J)
    (ht : ∀ z ∈ noiseBall n, ∀ s ∈ Icc (0:ℝ) 1, ∀ y ∈ J, mix F h s y z ∈ D)
    (hφ : Continuous φ) (hψ : LipschitzWith P ψ) :
    (∫ y in J, φ y * ⟪insertOne (fderiv ℝ ψ y)
      (ambient F h α y - (alternatingFormEquiv (E n) (k+1)).symm (α y)),ιMulti ℝ (k+2) e⟫) =
      trial F h β φ ψ e J := by
  let a := fun (i : Fin (k+2)) (y : E n) => φ y * ((-1:ℝ)^i.val * fderiv ℝ ψ y (e i))
  let f := fun (i : Fin (k+2)) (y z : E n) => a i y * integrand F h α (e ∘ i.succAbove) y z
  let μ := volume.restrict J
  let ν := volume.restrict (noiseBall n)
  obtain ⟨A,hA⟩ := hj.exists_bound_of_continuousOn hφ.continuousOn
  have hi (i : Fin (k+2)) : Integrable (Function.uncurry (f i)) (μ.prod ν) := by
    have hm : Measurable (a i) :=
      hφ.measurable.mul (measurable_const.mul
        ((show Continuous (fun d : E n →L[ℝ] ℝ => d (e i)) from
          continuous_id.clm_apply continuous_const).measurable.comp (measurable_fderiv ℝ ψ)))
    apply (H.integrand_integrable hh ha (e ∘ i.succAbove) hj).bdd_mul (c:=|A| * ((P:ℝ)*‖e i‖))
      (hm.comp measurable_fst).aestronglyMeasurable
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (hj.measurableSet.prod (noiseBall_compact n).measurableSet)]
      with p hp
    change ‖a i p.1‖ ≤ _
    unfold a
    rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact mul_le_mul ((hA _ hp.1).trans (le_abs_self _))
      (((fderiv ℝ ψ p.1).le_opNorm (e i)).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hψ) (norm_nonneg _)))
      (norm_nonneg _) (abs_nonneg _)
  have hi' : Integrable (fun p : E n × E n => ∑ i, f i p.1 p.2) (μ.prod ν) :=
    integrable_finsetSum _ fun i _ => hi i
  trans ∫ y in J, ∫ z in noiseBall n, ∑ i, f i y z
  · apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr (fun i => (hi i).prod_right_ae)] with y hy
    rw [insertOne_apply,Finset.mul_sum,integral_finsetSum (f:=fun i z => f i y z) _ (fun i _ => hy i)]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [inner_sub_left,inner_alternatingFormEquiv_symm_ιMulti,← mul_assoc]
    change a i y * residual F h α (e ∘ i.succAbove) y = _
    rw [H.residual_integral hh ha,← integral_const_mul]
  · rw [integral_integral_swap hi',trial]
    apply integral_congr_ae
    filter_upwards [noiseBall_ae n] with z hz
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hj.measurableSet,
      ae_restrict_of_ae (H.lip.choose_spec.ae_differentiableAt (μ:=volume))] with y hy hd
    have hu : y ∈ D := by
      simpa only [mix,sub_zero,one_smul,zero_smul,add_zero] using
        ht z hz 0 ⟨le_rfl,zero_le_one⟩ y hy
    have hv : flow F h z y ∈ D := by
      simpa only [mix_one,flow,Function.comp_apply] using
        ht z hz 1 ⟨zero_le_one,le_rfl⟩ y hy
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold f a
    rw [integrand_eq,he hu,he hv,H.flow_deriv hh z hd]
    unfold tangent
    simp only [Function.comp_def]
    ring

end Weighted

theorem weighted_residual_bound [NeZero n] (e : Fin (k+2) → E n)
    (L P : ℝ≥0) (M G B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : E n → ℝ}, Potential F → LipschitzWith L (gradient F) →
    ∀ {h : ℝ}, h ∈ Ioc (0:ℝ) 1 → ∀ {J : Set (E n)}, IsCompact J →
    (∫ y in J, charge F h y) ≤ B → ∀ {φ ψ : E n → ℝ},
    ContDiff ℝ ∞ φ → tsupport φ ⊆ J → (∀ y ∈ J, ‖fderiv ℝ φ y‖ ≤ M) →
    LipschitzWith P ψ → ∀ {Γ : E n → E n} {K : ℝ≥0}, LipschitzWith K Γ →
    ∀ {U D : Set (E n)}, IsOpen U → MapsTo Γ D U →
    (∀ z ∈ noiseBall n, ∀ s ∈ Icc (0:ℝ) 1, ∀ y ∈ J, mix F h s y z ∈ D) →
    ∀ {β : E n → Form n (k+1)}, ContDiffOn ℝ ∞ β U → (∀ x ∈ U, extDeriv β x = 0) →
    ∀ {α : E n → Form n (k+1)} {g : E n → ℝ}, Controlled F α g →
    EqOn α (weakPull Γ β) D → (∫ y, g y) ≤ G →
    ‖∫ y in J, φ y * ⟪insertOne (fderiv ℝ ψ y)
      (ambient F h α y - (alternatingFormEquiv (E n) (k+1)).symm (α y)),ιMulti ℝ (k+2) e⟫‖ ≤
        C * Real.sqrt h := by
  obtain ⟨C,hC,hb⟩ := Weighted.trial_bound e L P M G B
  refine ⟨C,hC,?_⟩
  intro F H hl h hh J hj hB φ ψ hφ hs hM hp Γ K hΓ U D ho hm ht β hβ hc α g ha he hG
  rw [Weighted.residual_trial H hh.1 ha he e hj ht hφ.continuous hp]
  refine hb H hl hh hj hB hφ hs hM hp hΓ ho hm ht hβ hc ha.measure ha.nonneg ha.integrable hG ?_
  filter_upwards [ha.energy] with x hx
  intro hD
  unfold EnergyAt
  rw [← he hD]
  exact hx

end
end Dar.Gibbs
