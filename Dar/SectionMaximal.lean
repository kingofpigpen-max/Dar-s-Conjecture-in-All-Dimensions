module

public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Average

@[expose] public section

/-!
# A differentiation basis ordered by height

We use outer measure throughout the covering estimate, so no
measurability of the supremum over heights is needed. The covering
condition only concerns the centers of intersecting sets.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Dar.Sections

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}

structure Family (μ : Measure X) where
  centers : Set X
  cell : X → ℝ → Set X
  large : X → ℝ → Set X
  factor : ℝ≥0∞
  finite : factor ≠ ∞
  compact : ∀ x ∈ centers, ∀ h ∈ Ioo (0:ℝ) 1, IsCompact (cell x h)
  inside : ∀ x ∈ centers, ∀ h ∈ Ioo (0:ℝ) 1, x ∈ interior (cell x h)
  bound : ∀ x ∈ centers, ∀ h ∈ Ioo (0:ℝ) 1, μ (large x h) ≤ factor * μ (cell x h)
  cover : ∀ x ∈ centers, ∀ h ∈ Ioo (0:ℝ) 1, ∀ y ∈ centers, ∀ k ∈ Ioo (0:ℝ) 1,
    (cell x h ∩ cell y k).Nonempty → h ≤ 2*k → x ∈ large y k

namespace Family
variable [BorelSpace X] [SecondCountableTopology X] (B : Family μ)

theorem maximal (g : X → ℝ≥0∞) (a : ℝ≥0∞) :
    a * μ {x | x ∈ B.centers ∧ ∃ h ∈ Ioo (0:ℝ) 1,
      a * μ (B.cell x h) ≤ ∫⁻ y in B.cell x h, g y ∂μ} ≤ B.factor * ∫⁻ y, g y ∂μ := by
  let C := Function.uncurry B.cell
  let E := Function.uncurry B.large
  let s := {p : X × ℝ | p.1 ∈ B.centers ∧ p.2 ∈ Ioo (0:ℝ) 1 ∧
    a * μ (C p) ≤ ∫⁻ y in C p, g y ∂μ}
  have hi (p) (hp : p ∈ s) : (interior (C p)).Nonempty :=
    ⟨p.1,B.inside _ hp.1 _ hp.2.1⟩
  obtain ⟨u,hu,hd,hc⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement C s Prod.snd 2
    one_lt_two (fun _ h => h.2.1.1.le) 1 (fun _ h => h.2.1.2.le)
    (fun p h => (hi p h).mono interior_subset)
  have hcnt := hd.countable_of_nonempty_interior fun p h => hi p (hu h)
  have hm (p) (hp : p ∈ u) : MeasurableSet (C p) :=
    (B.compact _ (hu hp).1 _ (hu hp).2.1).measurableSet
  have hcov : {x | x ∈ B.centers ∧ ∃ h ∈ Ioo (0:ℝ) 1,
      a * μ (B.cell x h) ≤ ∫⁻ y in B.cell x h, g y ∂μ} ⊆ ⋃ p ∈ u, E p := by
    rintro x ⟨hx,h,hh,hg⟩
    obtain ⟨p,hp,h₁,h₂⟩ := hc (x,h) ⟨hx,hh,hg⟩
    exact mem_iUnion₂.mpr ⟨p,hp,B.cover x hx h hh _ (hu hp).1 _ (hu hp).2.1 h₁ h₂⟩
  refine (mul_le_mul_right ((measure_mono hcov).trans (measure_biUnion_le μ hcnt E)) a).trans ?_
  rw [← ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' p : u, B.factor * ∫⁻ y in C p, g y ∂μ := by
      apply tsum_le_tsum
      intro p
      have hp := hu p.property
      calc
        _ ≤ a * (B.factor * μ (C p)) := mul_le_mul_right (B.bound _ hp.1 _ hp.2.1) _
        _ = B.factor * (a * μ (C p)) := mul_left_comm _ _ _
        _ ≤ _ := mul_le_mul_right hp.2.2 _
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left,← lintegral_biUnion hcnt hm hd g]
      exact mul_le_mul_right (setLIntegral_le_lintegral _ _) _

variable [IsLocallyFiniteMeasure μ] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : X → V}

theorem approximation [μ.WeaklyRegular] (hf : Integrable f μ) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ x ∂μ, x ∈ B.centers → ∃ g : X → V, Continuous g ∧ Integrable g μ ∧ ‖f x - g x‖ ≤ a ∧
      ∀ h ∈ Ioo (0:ℝ) 1, (∫ y in B.cell x h, ‖f y - g y‖ ∂μ) ≤ a * μ.real (B.cell x h) := by
  let d := ENNReal.ofReal a
  let s := {x | ¬ (x ∈ B.centers → ∃ g : X → V, Continuous g ∧ Integrable g μ ∧
    ‖f x - g x‖ ≤ a ∧ ∀ h ∈ Ioo (0:ℝ) 1,
      (∫ y in B.cell x h, ‖f y - g y‖ ∂μ) ≤ a * μ.real (B.cell x h))}
  change μ s = 0
  have hd : d ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  suffices h : d * μ s ≤ (1+B.factor) * 0 by
    rw [mul_zero,nonpos_iff_eq_zero,mul_eq_zero] at h
    exact h.resolve_left hd
  have ht : Tendsto (fun e : ℝ≥0∞ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto (ENNReal.Tendsto.const_mul ht
    (Or.inr (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,B.finite⟩)))
  filter_upwards [self_mem_nhdsWithin] with e he
  obtain ⟨g,hg,hg'⟩ := hf.exists_boundedContinuous_lintegral_sub_le (ne_of_gt he)
  let r := fun x => ‖f x - g x‖ₑ
  have hr : AEMeasurable r μ := (hf.sub hg').aestronglyMeasurable.eNorm
  have hs : s ⊆ {x | d ≤ r x} ∪ {x | x ∈ B.centers ∧ ∃ h ∈ Ioo (0:ℝ) 1,
      d * μ (B.cell x h) ≤ ∫⁻ y in B.cell x h, r y ∂μ} := by
    intro x hx
    by_contra hbad
    apply hx
    intro hxc
    refine ⟨g,g.continuous,hg',?_,?_⟩
    · by_contra! h'
      exact hbad (Or.inl (by simpa [d,r,ofReal_norm] using ENNReal.ofReal_le_ofReal h'.le))
    intro h hh
    by_contra! h'
    apply hbad (Or.inr ⟨hxc,_,hh,?_⟩)
    have hl := ENNReal.ofReal_le_ofReal h'.le
    rw [ENNReal.ofReal_mul ha.le,Measure.real_def,ENNReal.ofReal_toReal
      (B.compact x hxc _ hh).measure_lt_top.ne,
      ofReal_integral_norm_eq_lintegral_eNorm (f := fun y => f y - g y) (hf.sub hg').integrableOn] at hl
    exact hl
  refine (mul_le_mul_right ((measure_mono hs).trans (measure_union_le _ _)) d).trans ?_
  rw [mul_add,add_mul,one_mul]
  exact add_le_add ((mul_meas_ge_le_lintegral₀ hr d).trans hg) ((B.maximal r d).trans
    (mul_le_mul_right hg _))

def Shrinks (x : X) : Prop :=
  ∀ W ∈ 𝓝 x, ∀ᶠ h in 𝓝[>] (0:ℝ), B.cell x h ⊆ W

variable [μ.WeaklyRegular]

theorem differentiation (hf : Integrable f μ) :
    ∀ᵐ x ∂μ, x ∈ B.centers → B.Shrinks x → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ h in 𝓝[>] (0:ℝ), (∫ y in B.cell x h, ‖f y - f x‖ ∂μ) ≤ ε * μ.real (B.cell x h) := by
  have h (n : ℕ) := B.approximation hf (show 0 < 1 / ((n:ℝ)+1) by positivity)
  filter_upwards [ae_all_iff.mpr h] with x hx hxc hsh ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by positivity)
  let a := 1 / ((n:ℝ)+1)
  obtain ⟨g,hg,hg',h₁,h₂⟩ := hx n hxc
  have ha : 0 < a := by unfold a; positivity
  have hw : {y | ‖g y - g x‖ < a} ∈ 𝓝 x :=
    (isOpen_lt (hg.sub continuous_const).norm continuous_const).mem_nhds (by simpa using ha)
  filter_upwards [hsh _ hw,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht₀ ht₁
  have ht' : t ∈ Ioo (0:ℝ) 1 := ⟨ht₀,ht₁⟩
  have hc := B.compact x hxc t ht'
  have : IsFiniteMeasure (μ.restrict (B.cell x t)) := ⟨by simpa using hc.measure_lt_top (μ := μ)⟩
  have hr : Integrable (fun y => ‖f y - g y‖) (μ.restrict (B.cell x t)) := (hf.sub hg').norm.integrableOn
  calc
    _ ≤ ∫ y in B.cell x t, ‖f y - g y‖ + 2*a ∂μ := by
      apply setIntegral_mono_on (hf.integrableOn.sub (integrable_const (f x))).norm
        (hr.add (integrable_const _)) hc.measurableSet
      intro y hy
      have hy' : ‖g y - g x‖ < a := ht hy
      have h₃ := dist_triangle (f y) (g y) (f x)
      have h₄ := dist_triangle (g y) (g x) (f x)
      simp only [dist_eq_norm] at h₃ h₄
      rw [norm_sub_rev (g x) (f x)] at h₄
      change ‖f x - g x‖ ≤ a at h₁
      change ‖f y - f x‖ ≤ ‖f y - g y‖ + 2*a
      linarith only [h₁,h₃,h₄,hy']
    _ ≤ a * μ.real (B.cell x t) + μ.real (B.cell x t) * (2*a) := by
      rw [integral_add hr (integrable_const _),setIntegral_const,smul_eq_mul]
      exact add_le_add_left (h₂ t ht') _
    _ ≤ _ := by
      change a < ε / 3 at hn
      nlinarith [measureReal_nonneg (μ := μ) (s := B.cell x t)]

theorem local_differentiation {U : Set X} (hu : IsOpen U) (hf : LocallyIntegrableOn f U μ) :
    ∀ᵐ x ∂μ, x ∈ U → x ∈ B.centers → B.Shrinks x → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ h in 𝓝[>] (0:ℝ), (∫ y in B.cell x h, ‖f y - f x‖ ∂μ) ≤ ε * μ.real (B.cell x h) := by
  classical
  obtain ⟨W,hw,hu',hw'⟩ := hf.exists_nat_integrableOn
  have h (n : ℕ) := B.differentiation
    ((integrable_indicator_iff ((hw n).inter hu).measurableSet).mpr (hw' n))
  filter_upwards [ae_all_iff.mpr h] with x hx hxu hxc hsh ε hε
  obtain ⟨n,hn⟩ := mem_iUnion.mp (hu' hxu)
  have hn' : x ∈ W n ∩ U := ⟨hn,hxu⟩
  filter_upwards [hx n hxc hsh ε hε,hsh _ (((hw n).inter hu).mem_nhds hn'),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht' ht₀ ht₁
  refine le_trans (le_of_eq ?_) ht
  apply setIntegral_congr_fun (B.compact _ hxc _ ⟨ht₀,ht₁⟩).measurableSet
  intro y hy
  simp only [indicator_of_mem (ht' hy),indicator_of_mem hn']

end Family
end Dar.Sections
