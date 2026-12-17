module

public import Dar.MeanRelative

@[expose] public section

/-!
# A one-dimensional second derivative test

We record derivatives in a neighborhood of the base point to
justify differentiation a second time. The minimum test follows
from the mean value theorem on a short interval to the right.
-/

open MeasureTheory Set Filter Topology

namespace Dar.Prekopa

def Jet (f : ℝ → ℝ) (t a b : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ᶠ s in 𝓝 t, HasDerivAt f (g s) s) ∧ g t = a ∧ HasDerivAt g b t

namespace Jet

variable {f g : ℝ → ℝ} {t a b c d : ℝ}

theorem add (hf : Jet f t a b) (hg : Jet g t c d) :
    Jet (fun s => f s + g s) t (a+c) (b+d) := by
  obtain ⟨f',hf,ha,hb⟩ := hf
  obtain ⟨g',hg,hc,hd⟩ := hg
  exact ⟨fun s => f' s + g' s,(hf.and hg).mono (fun _ h => h.1.add h.2),
    congrArg₂ (·+·) ha hc,hb.add hd⟩

theorem sub (hf : Jet f t a b) (hg : Jet g t c d) :
    Jet (fun s => f s - g s) t (a-c) (b-d) := by
  obtain ⟨f',hf,ha,hb⟩ := hf
  obtain ⟨g',hg,hc,hd⟩ := hg
  exact ⟨fun s => f' s - g' s,(hf.and hg).mono (fun _ h => h.1.sub h.2),
    congrArg₂ (·-·) ha hc,hb.sub hd⟩

theorem const_mul (hf : Jet f t a b) (k : ℝ) :
    Jet (fun s => k * f s) t (k*a) (k*b) := by
  obtain ⟨f',hf,ha,hb⟩ := hf
  exact ⟨fun s => k * f' s,hf.mono (fun _ h => h.const_mul k),congrArg (k*·) ha,
    hb.const_mul k⟩

theorem mul (hf : Jet f t a b) (hg : Jet g t c d) :
    Jet (fun s => f s * g s) t (a*g t + f t*c) (b*g t + 2*a*c + f t*d) := by
  obtain ⟨f',hf,rfl,hb⟩ := hf
  obtain ⟨g',hg,rfl,hd⟩ := hg
  refine ⟨fun s => f' s*g s+f s*g' s,(hf.and hg).mono (fun _ h => h.1.fun_mul h.2),rfl,?_⟩
  convert (hb.fun_mul hg.self_of_nhds).add (hf.self_of_nhds.fun_mul hd) using 1
  ring

theorem exp (hf : Jet f t a b) :
    Jet (fun s => Real.exp (f s)) t (Real.exp (f t)*a) (Real.exp (f t)*(a^2+b)) := by
  obtain ⟨f',hf,rfl,hb⟩ := hf
  refine ⟨fun s => Real.exp (f s)*f' s,hf.mono (fun _ h => h.exp),rfl,?_⟩
  convert hf.self_of_nhds.exp.fun_mul hb using 1
  ring

theorem affine (t x y : ℝ) : Jet (fun s => x + (s-t)*y) t y 0 := by
  refine ⟨fun _ => y,Filter.Eventually.of_forall fun s => ?_,rfl,hasDerivAt_const t y⟩
  simpa using (((hasDerivAt_id' s).sub_const t).mul_const y).const_add x

theorem sum {ι : Type*} [Fintype ι] {F : ι → ℝ → ℝ} {a b : ι → ℝ}
    (h : ∀ i, Jet (F i) t (a i) (b i)) :
    Jet (fun s => ∑ i, F i s) t (∑ i, a i) (∑ i, b i) := by
  classical
  choose d hd he hh using h
  refine ⟨fun s => ∑ i, d i s,?_,Finset.sum_congr rfl (fun i _ => he i),
    HasDerivAt.fun_sum (fun i _ => hh i)⟩
  filter_upwards [eventually_all.mpr hd] with s hs
  exact HasDerivAt.fun_sum (fun i _ => hs i)

theorem nonneg (hf : Jet f t a b) (hmin : IsLocalMin f t) : 0 ≤ b := by
  obtain ⟨g,hg,_,hb⟩ := hf
  have hz : g t = 0 := hg.self_of_nhds.deriv.symm.trans hmin.deriv_eq_zero
  by_contra! h
  have ht : ∀ᶠ s in 𝓝[>] t, g s < 0 := by
    have hneg := (hasDerivAt_iff_tendsto_slope.mp hb).eventually (gt_mem_nhds h)
    filter_upwards [hneg.filter_mono (nhdsGT_le_nhdsNE t),self_mem_nhdsWithin] with s hs hst
    have hpos : t < s := hst
    change slope g t s < 0 at hs
    rw [slope_def_field,hz,sub_zero] at hs
    exact neg_of_div_neg_left hs (sub_pos.mpr hpos).le
  have hh : ∀ᶠ s in 𝓝[>] t, g s < 0 ∧ HasDerivAt f (g s) s ∧ f t ≤ f s :=
    ht.and ((hg.and hmin).filter_mono nhdsWithin_le_nhds)
  obtain ⟨r,hr,hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  obtain ⟨s,hs,hs'⟩ := exists_between (show t < r from hr)
  have hd (u) (hu : u ∈ Icc t s) : HasDerivAt f (g u) u := by
    rcases hu.1.eq_or_lt with he|he
    · rw [← he]; exact hg.self_of_nhds
    exact (hr' ⟨he,hu.2.trans_lt hs'⟩).2.1
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f g hs
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => hd u (Ioo_subset_Icc_self hu))
  exact ((hr' ⟨hu.1,hu.2.trans hs'⟩).1).not_ge
    ((div_nonneg (sub_nonneg.mpr (hr' ⟨hs,hs'⟩).2.2) (sub_pos.mpr hs).le).trans_eq he.symm)

end Jet

end Dar.Prekopa
