module

public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Topology.MetricSpace.ThickenedIndicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Continuous tests determine conditional means

Approximate the indicator of each closed set from outside by bounded
continuous functions, and pass to the limit in the vector integrals.
-/

open MeasureTheory Filter Topology Set

namespace Dar.Coupling

variable {X V : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {Λ : Measure X} {f g : X → V}

private theorem test_zero (hf : Integrable f Λ)
    (h : ∀ a : C(X,ℝ), (∫ x, a x • f x ∂Λ) = 0) : f =ᵐ[Λ] 0 := by
  apply ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hf
  intro s hs
  obtain ⟨u, _, hu, hu'⟩ : ∃ u, StrictAnti u ∧ (∀ i : ℕ, u i ∈ Ioo 0 1) ∧
      Tendsto u atTop (𝓝 (0 : ℝ)) := exists_seq_strictAnti_tendsto' zero_lt_one
  let a (i : ℕ) : C(X,ℝ) := ⟨fun x => thickenedIndicator (hu i).1 s x,
    NNReal.continuous_coe.comp (thickenedIndicator (hu i).1 s).continuous⟩
  have ht : Tendsto (fun i => ∫ x, a i x • f x ∂Λ) atTop (𝓝 (∫ x, s.indicator f x ∂Λ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun i => (a i).continuous.aestronglyMeasurable.smul hf.aestronglyMeasurable) hf.norm
    · intro i
      refine Eventually.of_forall fun x => ?_
      have hle : ‖a i x‖ ≤ 1 := by
        change ‖((thickenedIndicator (hu i).1 s x : NNReal) : ℝ)‖ ≤ _
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast thickenedIndicator_le_one (hu i).1 s x
      change ‖a i x • f x‖ ≤ _
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) hle
    · refine Eventually.of_forall fun x => ?_
      have ht' := tendsto_pi_nhds.mp
        (thickenedIndicator_tendsto_indicator_closure (fun i => (hu i).1) hu' s) x
      rw [hs.closure_eq] at ht'
      have hh := (NNReal.tendsto_coe.mpr ht').smul (tendsto_const_nhds (x := f x))
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx] at hh ⊢
        simp only [NNReal.coe_one, one_smul] at hh
        exact hh
      · rw [indicator_of_notMem hx] at hh ⊢
        simp only [NNReal.coe_zero, zero_smul] at hh
        exact hh
  rw [integral_indicator hs.measurableSet] at ht
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun i => (h (a i)).symm)

variable [CompactSpace X]

omit [CompleteSpace V] in
theorem integrable_test (hf : Integrable f Λ) (a : C(X,ℝ)) :
    Integrable (fun x => a x • f x) Λ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn a.continuous.continuousOn
  exact hf.bdd_smul M a.continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => hM x (mem_univ x))

/-- An integrable vector field is determined up to null sets by its
integrals against continuous scalar functions. -/
theorem ae_eq_of_test (hf : Integrable f Λ) (hg : Integrable g Λ)
    (h : ∀ a : C(X,ℝ), (∫ x, a x • f x ∂Λ) = ∫ x, a x • g x ∂Λ) :
    f =ᵐ[Λ] g := by
  have hd : f - g =ᵐ[Λ] 0 := by
    apply test_zero (hf.sub hg)
    intro a
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub (integrable_test hf a) (integrable_test hg a), h, sub_self]
  exact hd.mono fun x hx => sub_eq_zero.mp hx

end Dar.Coupling
