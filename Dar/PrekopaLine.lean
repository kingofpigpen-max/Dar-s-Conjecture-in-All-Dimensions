module

public import Dar.PrekopaFlux

@[expose] public section

/-!
# Integration over a fixed interval

The mean w solves the averaged first derivative equation. This
makes the antiderivative used for the test vector vanish at both
ends of the interval.
-/

open Set Filter Topology MeasureTheory intervalIntegral
open scoped RealInnerProductSpace

namespace Dar.Prekopa

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g g' g'' : ℝ → E →L[ℝ] E} {V V' : ℝ → E} {H : ℝ → ℝ} {a b : ℝ}

theorem integral_apply (hg : Continuous g) (a b : ℝ) (w : E) :
    (∫ t in a..b, g t w) = (∫ t in a..b, g t) w :=
  (ContinuousLinearMap.apply ℝ E w).intervalIntegral_comp_comm (hg.intervalIntegrable a b)

theorem integral_form (hg : Continuous g) (a b : ℝ) (v w : E) :
    (∫ t in a..b, ⟪g t v,w⟫) = ⟪(∫ t in a..b, g t) v,w⟫ := by
  rw [← integral_apply hg]
  simp_rw [real_inner_comm w]
  exact (innerSL ℝ w).intervalIntegral_comp_comm
    ((hg.clm_apply continuous_const).intervalIntegrable a b)

theorem line_estimate (hab : a ≤ b) (hg : Continuous g) (hv : Continuous V)
    (hh : Continuous H) (h : ∀ y ∈ Icc a b, Along g g' g'' V V' H y)
    {w : E} (hw : (∫ t in a..b, g t) w = ∫ t in a..b, V t) :
    (∫ t in a..b, H t) ≤ ⟪(∫ t in a..b, g t) w,w⟫ := by
  let u := trial g V a w
  have ha : u a = 0 := by simp [u,trial]
  have hwc : Continuous (fun y => g y w) := hg.clm_apply continuous_const
  have hb : u b = 0 := by
    unfold u trial
    rw [intervalIntegral.integral_sub (hwc.intervalIntegrable _ _) (hv.intervalIntegrable _ _),
      integral_apply hg,hw,sub_self,map_zero]
  have df (y) (hy : y ∈ Icc a b) : DifferentiableAt ℝ (flux g' V u) y :=
    ((h y hy).flux_deriv (trial_differentiable (h y hy) hg hv a w).hasDerivAt).differentiableAt
  have hf : ContinuousOn (flux g' V u) (Icc a b) :=
    fun y hy => (df y hy).continuousAt.continuousWithinAt
  have hc : Continuous (fun y => ⟪g y w,w⟫) := hwc.inner continuous_const
  have hi := sub_le_integral_of_hasDeriv_right_of_le hab hf
    (fun y hy => (df y (Ioo_subset_Icc_self hy)).hasDerivAt.hasDerivWithinAt)
    (hc.sub hh).integrableOn_Icc (fun y hy => trial_bound
      ((isOpen_Ioo.eventually_mem hy).mono fun s hs => h s (Ioo_subset_Icc_self hs))
      hg hv a w)
  simp only [Pi.sub_apply] at hi
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) (hh.intervalIntegrable _ _),
    integral_form hg] at hi
  simpa only [flux,ha,hb,inner_zero_right,mul_zero,add_zero,sub_zero,sub_nonneg] using hi

theorem definite_integral (hab : a < b) (hg : Continuous g)
    (hd : ∀ t ∈ Ioo a b, Definite (g t)) : Definite (∫ t in a..b, g t) := by
  intro x hx
  rw [← integral_form hg]
  have hc : Continuous (fun t => ⟪g t x,x⟫) :=
    (hg.clm_apply continuous_const).inner continuous_const
  have hp : ∀ t ∈ Ioo a b, 0 < ⟪g t x,x⟫ := fun t ht => hd t ht x hx
  obtain ⟨z,hz,hz'⟩ := exists_between hab
  refine intervalIntegral.integral_pos hab hc.continuousOn (fun t ht => ?_)
    ⟨z,⟨hz.le,hz'.le⟩,hp z ⟨hz,hz'⟩⟩
  rcases ht.2.eq_or_lt with he|hlt
  · subst t
    apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio b)))
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds hab)] with t ht ht'
    exact (hp t ⟨ht',ht⟩).le
  · exact (hp t ⟨ht.1,hlt⟩).le

end Dar.Prekopa
