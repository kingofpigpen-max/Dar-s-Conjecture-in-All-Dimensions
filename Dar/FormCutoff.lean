module

public import Dar.FormSmallLevel
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

/-!
# Integration over a superlevel set

A scalar balance identity tests a flux against functions of the level.
A strictly inward flux at a given level makes the cutoff term
nonnegative. A second strictly inward field removes the need for
strictness. The limiting argument uses no regularity of the measure
on individual levels.
-/

open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace Dar.Forms

noncomputable section

def levelCutoff (t : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  Real.smoothTransition (n * (r-t))

theorem cutoff_contDiff (t : ℝ) (n : ℕ) : ContDiff ℝ 1 (levelCutoff t n) :=
  (Real.smoothTransition.contDiff (n := 1)).comp (by fun_prop)

theorem cutoff_deriv_nonneg (t : ℝ) (n : ℕ) (r : ℝ) : 0 ≤ deriv (levelCutoff t n) r := by
  have h : Monotone (levelCutoff t n) := by
    intro x y hxy
    exact Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy _)
      (Nat.cast_nonneg n))
  exact h.deriv_nonneg

theorem cutoff_below {t r : ℝ} (hr : r < t) (n : ℕ) : deriv (levelCutoff t n) r = 0 := by
  have h : levelCutoff t n =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [gt_mem_nhds hr] with x hx
    exact Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (sub_nonpos.mpr hx.le))
  rw [h.deriv_eq,deriv_const]

theorem cutoff_above {t r : ℝ} {n : ℕ} (hr : 1 < n * (r-t)) :
    deriv (levelCutoff t n) r = 0 := by
  have hc : Continuous (fun x : ℝ => n * (x-t)) := by fun_prop
  have h : levelCutoff t n =ᶠ[𝓝 r] fun _ => 1 := by
    filter_upwards [(hc.continuousAt (x := r)).eventually (lt_mem_nhds hr)] with x hx
    exact Real.smoothTransition.one_of_one_le hx.le
  rw [h.deriv_eq,deriv_const]

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] {f D N : M → ℝ} {t : ℝ}

theorem cutoff_sign (hf : Continuous f) (hN : Continuous N)
    (hn : ∀ x, f x = t → 0 < N x) :
    ∀ᶠ n : ℕ in atTop, ∀ x, 0 ≤ deriv (levelCutoff t n) (f x) * N x := by
  have hs : ∀ᶠ r in 𝓝 t, ∀ x ∈ (univ : Set M), f x = r → 0 < N x := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    by_cases h : f x = t
    · filter_upwards [((hN.comp continuous_snd).continuousAt (x := (t,x))).eventually
        (lt_mem_nhds (hn x h))] with p hp using fun _ => hp
    have hd : Continuous (fun p : ℝ × M => f p.2 - p.1) := by fun_prop
    filter_upwards [(hd.continuousAt (x := (t,x))).eventually_ne (y := 0)
      (sub_ne_zero.mpr h)] with p hp using fun e => (hp (sub_eq_zero.mpr e)).elim
  obtain ⟨δ,hδ,hh⟩ := Metric.eventually_nhds_iff_ball.mp hs
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1/δ))] with n hn'
  intro x
  rcases lt_or_ge (f x) t with hx|hx
  · rw [cutoff_below hx,zero_mul]
  rcases lt_or_ge (f x - t) δ with h|h
  · have hm : f x ∈ Metric.ball t δ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hx)]
      exact h
    exact mul_nonneg (cutoff_deriv_nonneg _ _ _) (hh (f x) hm x (mem_univ _) rfl).le
  have hl := ((div_lt_iff₀ hδ).mp hn').trans_le
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n))
  rw [cutoff_above hl,zero_mul]

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]

theorem cutoff_integral (μ : Measure M) [IsFiniteMeasure μ] (t : ℝ)
    (hf : Continuous f) (hD : Continuous D) :
    Tendsto (fun n => ∫ x, levelCutoff t n (f x) * D x ∂μ)
      atTop (𝓝 (∫ x in {x | t < f x}, D x ∂μ)) := by
  rw [← integral_indicator (measurableSet_lt measurable_const hf.measurable)]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖D x‖)
    (fun n => (((cutoff_contDiff t n).continuous.comp hf).mul hD).aestronglyMeasurable)
    (hD.norm.integrable_of_hasCompactSupport (.of_compactSpace _)) ?_ ?_
  · intro n
    apply Eventually.of_forall
    intro x
    rw [norm_mul,Real.norm_eq_abs,levelCutoff,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  apply Eventually.of_forall
  intro x
  apply tendsto_const_nhds.congr'
  by_cases h : t < f x
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (1/(f x-t)))] with n hn
    rw [indicator_of_mem (show x ∈ {x | t < f x} from h),levelCutoff,
      Real.smoothTransition.one_of_one_le ((div_le_iff₀ (sub_pos.mpr h)).mp hn),one_mul]
  · filter_upwards with n
    rw [indicator_of_notMem (show x ∉ {x | t < f x} from h),levelCutoff,
      Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
        (sub_nonpos.mpr (le_of_not_gt h))),zero_mul]

/-- Divergence `D` and inward component `N` of a flux tested on scalar
functions of the defining function `f`. -/
def FluxBalance (μ : Measure M) (f D N : M → ℝ) : Prop :=
  ∀ χ : ℝ → ℝ, ContDiff ℝ 1 χ →
    (∫ x, χ (f x) * D x ∂μ) + (∫ x, deriv χ (f x) * N x ∂μ) = 0

theorem FluxBalance.strict (hb : FluxBalance μ f D N) (hf : Continuous f)
    (hD : Continuous D) (hN : Continuous N) (hn : ∀ x, f x = t → 0 < N x) :
    (∫ x in {x | t < f x}, D x ∂μ) ≤ 0 := by
  apply le_of_tendsto (cutoff_integral μ t hf hD)
  filter_upwards [cutoff_sign hf hN hn] with n hn'
  have hp : 0 ≤ ∫ x, deriv (levelCutoff t n) (f x) * N x ∂μ := integral_nonneg hn'
  linarith only [hp,hb _ (cutoff_contDiff t n)]

variable {D' N' : M → ℝ}

private theorem integral_combination {g : M → ℝ} (hg : Continuous g)
    (hD : Continuous D) (hD' : Continuous D') (s : ℝ) :
    (∫ x, g x * (D x + s * D' x) ∂μ) =
      (∫ x, g x * D x ∂μ) + s * ∫ x, g x * D' x ∂μ := by
  have hu := (hg.mul hD).integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  have hv := (hg.mul hD').integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  simp_rw [mul_add,mul_left_comm (g _) s]
  erw [integral_add hu (hv.const_mul s),integral_const_mul]
  rfl

theorem FluxBalance.add_mul (hb : FluxBalance μ f D N) (hc : FluxBalance μ f D' N')
    (hf : Continuous f) (hD : Continuous D) (hN : Continuous N)
    (hD' : Continuous D') (hN' : Continuous N') (s : ℝ) :
    FluxBalance μ f (fun x => D x + s * D' x) (fun x => N x + s * N' x) := by
  intro χ hχ
  erw [integral_combination (hχ.continuous.comp hf) hD hD' s,
    integral_combination (hχ.continuous_deriv_one.comp hf) hN hN' s]
  simp only [Function.comp_apply]
  linear_combination hb _ hχ + s * hc _ hχ

theorem FluxBalance.nonpos (hb : FluxBalance μ f D N) (hc : FluxBalance μ f D' N')
    (hf : Continuous f) (hD : Continuous D) (hN : Continuous N)
    (hD' : Continuous D') (hN' : Continuous N')
    (hn : ∀ x, f x = t → 0 ≤ N x) (hn' : ∀ x, f x = t → 0 < N' x) :
    (∫ x in {x | t < f x}, D x ∂μ) ≤ 0 := by
  let U := {x | t < f x}
  have h (s : ℝ) (hs : 0 < s) :
      (∫ x in U, D x ∂μ) + s * (∫ x in U, D' x ∂μ) ≤ 0 := by
    have h₁ := hb.add_mul hc hf hD hN hD' hN' s
    have h₂ := h₁.strict hf (hD.add (continuous_const.mul hD'))
      (hN.add (continuous_const.mul hN')) (t := t)
      (fun x hx => add_pos_of_nonneg_of_pos (hn x hx) (mul_pos hs (hn' x hx)))
    have hu := hD.integrable_of_hasCompactSupport (μ := μ.restrict U) (.of_compactSpace _)
    have hv := hD'.integrable_of_hasCompactSupport (μ := μ.restrict U) (.of_compactSpace _)
    rw [integral_add hu (hv.const_mul s),integral_const_mul] at h₂
    exact h₂
  have h₀ : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun s : ℝ => (∫ x in U, D x ∂μ) + s * (∫ x in U, D' x ∂μ))
      (𝓝[>] 0) (𝓝 (∫ x in U, D x ∂μ)) := by
    simpa only [zero_mul,add_zero] using
      (tendsto_const_nhds (x := ∫ x in U, D x ∂μ)).add
        (h₀.mul_const (∫ x in U, D' x ∂μ))
  exact le_of_tendsto ht (eventually_mem_nhdsWithin.mono fun s hs => h s hs)

end

end Dar.Forms
