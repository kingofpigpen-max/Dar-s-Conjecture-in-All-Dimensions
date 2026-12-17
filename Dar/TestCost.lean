module

public import Dar.TestCutoff

@[expose] public section

/-!
# Squared error of smooth tests

At points outside the open set, convergence follows from vanishing
of the test and all its approximants. Values on null level sets
do not enter the argument.
-/

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Dar.Gibbs.Test
open Competitor

noncomputable section

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U B : Set (E n)} {f : E n → V} {C : ℝ}

def error (f g : E n → V) (y : E n) : ℝ := ‖f y-g y‖^2

def cost (f g : E n → V) : ℝ := ∫ y, error f g y

structure Bound (B : Set (E n)) (C : ℝ) (f : E n → V) : Prop where
  meas : StronglyMeasurable f
  norm_le : ∀ y, ‖f y‖ ≤ C
  outside : ∀ y, y ∉ B → f y = 0

variable {g : E n → V} {D : ℝ}

omit [NormedSpace ℝ V] in
theorem error_bound (hf : Bound B C f) (hg : Bound B D g) (y : E n) :
    ‖error f g y‖ ≤ B.indicator (fun _ => (C+D)^2) y := by
  by_cases h : y ∈ B
  · rw [indicator_of_mem h,error,Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (hf.norm_le y) (hg.norm_le y))) _
  simp [error,hf.outside y h,hg.outside y h,h]

omit [NormedSpace ℝ V] in
theorem error_meas (hf : Bound B C f) (hg : Bound B D g) :
    AEStronglyMeasurable (error f g) volume :=
  ((hf.meas.sub hg.meas).norm.pow 2).aestronglyMeasurable

omit [NormedSpace ℝ V] in
theorem error_integrable (hB : IsCompact B) (hf : Bound B C f) (hg : Bound B D g) :
    Integrable (error f g) :=
  ((integrable_indicator_iff hB.measurableSet).mpr
    (integrableOn_const (C:=(C+D)^2) hB.measure_lt_top.ne)).mono' (error_meas hf hg)
      (Eventually.of_forall (error_bound hf hg))

omit [NormedSpace ℝ V] in
theorem tendsto_cost {I : Type*} {l : Filter I} [l.IsCountablyGenerated]
    {φ ψ : I → E n → V} (hB : IsCompact B)
    (hφ : ∀ i, Bound B C (φ i)) (hψ : ∀ i, Bound B D (ψ i))
    (hf : ∀ᵐ y ∂volume, Tendsto (fun i => φ i y) l (𝓝 (f y)))
    (hg : ∀ᵐ y ∂volume, Tendsto (fun i => ψ i y) l (𝓝 (g y))) :
    Tendsto (fun i => cost (φ i) (ψ i)) l (𝓝 (cost f g)) := by
  apply tendsto_integral_filter_of_dominated_convergence (B.indicator (fun _ => (C+D)^2))
  · exact Eventually.of_forall fun i => error_meas (hφ i) (hψ i)
  · exact Eventually.of_forall fun i => Eventually.of_forall (error_bound (hφ i) (hψ i))
  · exact (integrable_indicator_iff hB.measurableSet).mpr (integrableOn_const hB.measure_lt_top.ne)
  · exact (hf.and hg).mono fun _ h => (h.1.sub h.2).norm.pow 2

theorem local_test (hB : IsCompact B) (hf : Bound B C f) (ho : IsOpen U) (hu : U ⊆ B)
    (hc : ContinuousOn f U) (ha : ∀ᵐ y ∂volume, f y ≠ 0 → y ∈ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E n → V, ContDiff ℝ ∞ g ∧ tsupport g ⊆ U ∧ Bound B (1+C) g ∧ cost f g < ε := by
  obtain ⟨g,hg,hs,hg',ht⟩ := smooth_sequence ho hc hf.norm_le
  have h₁ (i) : Bound B (1+C) (g i) :=
    ⟨(hg i).continuous.stronglyMeasurable,hg' i,fun y hy => image_eq_zero_of_notMem_tsupport
      (fun h => hy (hu (hs i h)))⟩
  have h₂ : ∀ᵐ y ∂volume, Tendsto (fun i => g i y) atTop (𝓝 (f y)) := by
    filter_upwards [ha] with y hy
    by_cases h : y ∈ U
    · exact ht y h
    have hz (i) : g i y = 0 := image_eq_zero_of_notMem_tsupport (fun he => h (hs i he))
    have he : f y = 0 := by_contra fun hn => h (hy hn)
    simp only [he,hz]
    exact tendsto_const_nhds
  have hv := tendsto_cost (φ:=fun _ => f) (f:=f) hB (fun _ => hf) h₁
    (Eventually.of_forall fun _ => tendsto_const_nhds) h₂
  have he : cost f f = 0 := by simp [cost,error]
  rw [he] at hv
  obtain ⟨i,hi⟩ := (hv.eventually (gt_mem_nhds hε)).exists
  exact ⟨g i,hg i,hs i,h₁ i,hi⟩

end
end Dar.Gibbs.Test
