module

public import Dar.PrekopaLine

@[expose] public section

/-!
# Integration over an open slice

First restrict the fiber to a fixed compact subinterval. As the
subinterval exhausts the slice, both the integral and the contracted
first and second derivatives converge. Only the limiting integral
needs to be invertible to pass the inequality to the limit.
-/

open Set Filter Topology MeasureTheory intervalIntegral
open scoped RealInnerProductSpace

namespace Dar.Prekopa

private theorem tendsto_trim {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : Continuous f) (a b : ℝ) :
    Tendsto (fun t : ℝ => ∫ s in (a+t)..(b-t), f s) (𝓝[>] 0) (𝓝 (∫ s in a..b, f s)) := by
  have hp := continuous_primitive (μ := volume) hf.intervalIntegrable a
  have hc : Continuous (fun t : ℝ => ∫ s in (a+t)..(b-t), f s) := by
    have he (t : ℝ) : (∫ s in (a+t)..(b-t), f s) =
        (∫ s in a..(b-t), f s) - ∫ s in a..(a+t), f s :=
      eq_sub_iff_add_eq'.mpr (integral_add_adjacent_intervals
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _))
    simp_rw [he]
    exact (hp.comp (continuous_const.sub continuous_id)).sub (hp.comp (continuous_const.add continuous_id))
  simpa using hc.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g g' g'' : ℝ → E →L[ℝ] E} {V V' : ℝ → E} {H : ℝ → ℝ} {a b : ℝ}

theorem open_estimate (hab : a < b) (hg : Continuous g) (hv : Continuous V)
    (hh : Continuous H) (h : ∀ y ∈ Ioo a b, Along g g' g'' V V' H y) :
    (∫ t in a..b, H t) ≤ ⟪(∫ t in a..b, V t),Ring.inverse (∫ t in a..b, g t) (∫ t in a..b, V t)⟫ := by
  have hG := tendsto_trim hg a b
  have hV := tendsto_trim hv a b
  have hd := definite_integral hab hg (fun _ hy => (h _ hy).definite)
  have hi := (differentiableAt_inverse (𝕜 := ℝ) hd.isUnit).continuousAt.tendsto.comp hG
  have heval : Continuous (fun p : (E →L[ℝ] E) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hlim := heval.continuousAt.tendsto.comp (hi.prodMk_nhds hV)
  apply le_of_tendsto_of_tendsto (tendsto_trim hh a b) (hV.inner hlim)
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < (b-a)/2 by linarith))] with t ht ht'
  have ht0 : 0 < t := ht
  have ht1 : t < (b-a)/2 := ht'
  have ht2 : a+t < b-t := by linarith
  have h' (s) (hs : s ∈ Icc (a+t) (b-t)) := h s
    (show s ∈ Ioo a b from ⟨lt_of_lt_of_le (by linarith) hs.1,lt_of_le_of_lt hs.2 (by linarith)⟩)
  have hdt := definite_integral ht2 hg (fun _ hs => (h' _ (Ioo_subset_Icc_self hs)).definite)
  have hw := hdt.inverse_apply (∫ s in (a+t)..(b-t), V s)
  have he := line_estimate ht2.le hg hv hh h' hw
  rw [hw] at he
  exact he

theorem slice_estimate (hab : a < b) (hg : Continuous g) (hv : Continuous V)
    (hh : Continuous H) (h : ∀ y ∈ Ioo a b, Along g g' g'' V V' H y)
    (hs : ∀ y, y ∉ Ioo a b → g y = 0 ∧ V y = 0 ∧ H y = 0) :
    Definite (∫ t, g t) ∧ ∀ w, (∫ t, g t) w = ∫ t, V t →
      (∫ t, H t) ≤ ⟪(∫ t, g t) w,w⟫ := by
  have hG : Function.support g ⊆ Ioc a b := fun x hx => Ioo_subset_Ioc_self
    (Classical.byContradiction fun hy => hx (hs x hy).1)
  have hV : Function.support V ⊆ Ioc a b := fun x hx => Ioo_subset_Ioc_self
    (Classical.byContradiction fun hy => hx (hs x hy).2.1)
  have hH : Function.support H ⊆ Ioc a b := fun x hx => Ioo_subset_Ioc_self
    (Classical.byContradiction fun hy => hx (hs x hy).2.2)
  rw [← integral_eq_integral_of_support_subset hG,← integral_eq_integral_of_support_subset hV,
    ← integral_eq_integral_of_support_subset hH]
  have hd := definite_integral hab hg (fun _ hy => (h _ hy).definite)
  refine ⟨hd,fun w hw => ?_⟩
  have he := open_estimate hab hg hv hh h
  have hw' : Ring.inverse (∫ t in a..b, g t) (∫ t in a..b, V t) = w := by
    rw [← hw,← mul_apply_eq_comp,Ring.inverse_mul_cancel _ hd.isUnit,one_apply_eq_self]
  rw [hw',← hw] at he
  exact he

end Dar.Prekopa
