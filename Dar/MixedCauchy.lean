module

public import Dar.FullMeasureLimit
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

/-!
# Identification of a local Cauchy limit

On a set of finite measure the mixed estimate gives a Cauchy filter
in the space of integrable functions. Compactly supported test
functions determine the limit on each open subset.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff

namespace Dar.Sections

variable {X ι : Type*} [MeasurableSpace X] {l : Filter ι} {μ : Measure X}
  {F : ι → X → ℝ}

theorem cauchy_integral [l.NeBot] (hm : ∀ᶠ i in l, Integrable (F i) μ)
    (hc : Tendsto (fun p : ι × ι => eLpNorm (F p.1 - F p.2) 1 μ) (l ×ˢ l) (𝓝 0)) :
    ∃ f : X → ℝ, Integrable f μ ∧ Tendsto (fun i => eLpNorm (F i - f) 1 μ) l (𝓝 0) := by
  classical
  let G := fun i => if Integrable (F i) μ then F i else 0
  have he : ∀ᶠ i in l, G i = F i := hm.mono fun _ h => ite_eq_left h
  have hg (i) : MemLp (G i) 1 μ := by
    rw [memLp_one_iff_integrable]
    unfold G
    split
    · assumption
    · exact integrable_zero _ _ _
  let T := fun i => (hg i).toLp (G i)
  have hT : Cauchy (l.map T) := by
    apply cauchy_map_iff'.mpr
    apply uniformity_basis_edist.tendsto_right_iff.mpr
    intro ε hε
    filter_upwards [tendsto_fst.eventually he,tendsto_snd.eventually he,
      hc.eventually (gt_mem_nhds hε)] with p h₁ h₂ hp
    change edist (T p.1) (T p.2) < ε
    unfold T
    rw [Lp.edist_toLp_toLp,h₁,h₂]
    exact hp
  obtain ⟨f,hf⟩ := cauchy_map_iff_exists_tendsto.mp hT
  refine ⟨f,memLp_one_iff_integrable.mp (Lp.memLp f),?_⟩
  have hlim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' G hg f (Lp.memLp f)).mp
    (by rwa [Lp.toLp_coeFn])
  exact hlim.congr' (he.mono fun i hi => by rw [hi])

theorem cauchy_of_mixed [IsFiniteMeasure μ]
    (hm : ∀ᶠ i in l, MemLp (F i) (3/2) μ)
    (hc : Tendsto (fun p : ι × ι => eLpNorm (F p.1 - F p.2) (3/2) μ) (l ×ˢ l) (𝓝 0)) :
    Tendsto (fun p : ι × ι => eLpNorm (F p.1 - F p.2) 1 μ) (l ×ˢ l) (𝓝 0) := by
  have he : (1:ℝ≥0∞) ≤ 3/2 := by
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    norm_num
  let a := (1:ℝ) / (1:ℝ≥0∞).toReal - 1 / (3/2:ℝ≥0∞).toReal
  have ha : 0 ≤ a := by norm_num [a]
  have ht : Tendsto (fun p : ι × ι => eLpNorm (F p.1 - F p.2) (3/2) μ * μ univ ^ a)
      (l ×ˢ l) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hc
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg ha (measure_ne_top μ univ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [tendsto_fst.eventually hm,tendsto_snd.eventually hm] with p hp hq
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ he (hp.sub hq).aestronglyMeasurable

theorem tendsto_test {g f : X → ℝ} (hm : ∀ᶠ i in l, Integrable (F i) μ)
    (hf : Integrable f μ) (ht : Tendsto (fun i => eLpNorm (F i - f) 1 μ) l (𝓝 0))
    (hg : AEStronglyMeasurable g μ) {C : ℝ} (hc : ∀ x, ‖g x‖ ≤ C) :
    Tendsto (fun i => ∫ x, g x * F i x ∂μ) l (𝓝 (∫ x, g x * f x ∂μ)) := by
  have hgm := hm.mono fun _ hi => hi.bdd_mul hg (Eventually.of_forall hc)
  apply tendsto_integral_of_L1' _ hgm
  have hb : Tendsto (fun i => ENNReal.ofReal C * eLpNorm (F i - f) 1 μ) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ht (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hgm] with i hi
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (hi.sub (hf.bdd_mul hg (Eventually.of_forall hc))).aestronglyMeasurable ?_ _
  apply Eventually.of_forall
  intro x
  simp only [Pi.sub_apply,← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (hc x) (norm_nonneg _)

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [FiniteDimensional ℝ X]

theorem identify_mixed [l.NeBot] [IsFiniteMeasure μ]
    (hm : ∀ᶠ i in l, MemLp (F i) (3/2) μ)
    (hc : Tendsto (fun p : ι × ι => eLpNorm (F p.1 - F p.2) (3/2) μ) (l ×ˢ l) (𝓝 0))
    {U : Set X} (hu : IsOpen U) {c : ℝ}
    (ht : ∀ g : X → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      Tendsto (fun i => ∫ x, g x * F i x ∂μ) l (𝓝 (∫ x, g x * c ∂μ))) :
    Tendsto (fun v => F v.1 v.2) (full l (μ.restrict U)) (𝓝 c) := by
  have hp : (1:ℝ≥0∞) ≤ 3/2 := by
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    norm_num
  have hi : ∀ᶠ i in l, Integrable (F i) μ := hm.mono fun _ h => h.integrable hp
  obtain ⟨f,hf,hlim⟩ := cauchy_integral hi (cauchy_of_mixed hm hc)
  have he : f =ᵐ[μ.restrict U] fun _ => c := by
    apply (ae_restrict_iff' hu.measurableSet).mpr
    refine (hu.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hf.sub (integrable_const c)).locallyIntegrable.locallyIntegrableOn U) ?_).mono
      (fun _ hx hu' => sub_eq_zero.mp (hx hu'))
    intro g hg hk hs
    obtain ⟨M,hM⟩ := hk.exists_bound_of_continuous hg.continuous
    have hb := hg.continuous.aestronglyMeasurable (μ:=μ)
    have ha := Eventually.of_forall (f:=ae μ) hM
    have hh := tendsto_nhds_unique (tendsto_test hi hf hlim hb hM) (ht g hg hk hs)
    simp only [Pi.sub_apply,smul_eq_mul,mul_sub]
    rw [integral_sub (hf.bdd_mul hb ha) ((integrable_const c).bdd_mul hb ha),hh,sub_self]
  apply full_tendsto (g:=F)
  apply tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun i => ?_
  rw [eLpNorm_congr_ae ((EventuallyEq.refl _ (F i)).sub he.symm)]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

end Dar.Sections
