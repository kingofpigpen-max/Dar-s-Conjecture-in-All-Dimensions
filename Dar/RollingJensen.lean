module

public import Dar.Rolling
import PaperLib.Analysis.ParabolicViscosity.JensenLemma
import TauCeti.Analysis.Convex.Midpoint

@[expose] public section

/-!
# Uniform convexity from second differences

Jensen's contact lemma gives a quantitative midpoint estimate on almost
every line of a fixed direction. Continuity gives the estimate on all
parallel lines, and the midpoint criterion gives strong convexity.
-/

open Set Convex Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise

namespace Dar.Rolling
open Competitor

private theorem midpoint_lower {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hcont : Continuous f) {c : ℝ} (hc : 0 < c)
    (ha : ∀ᵐ x ∂volume, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c * t^2 < f (x+t) + f (x-t) - 2 * f x) :
    c/2 ≤ f 1 + f (-1) - 2 * f 0 := by
  by_contra! hv
  let q := c / 4
  let l := (f 1 - f (-1)) / 2
  let g (x : ℝ) := f x - q * x^2 - l * x
  have hg : Continuous g := by unfold g; fun_prop
  have hp : g 1 < g 0 := by dsimp [g, q, l]; linarith
  have hm : g (-1) < g 0 := by dsimp [g, q, l]; linarith
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0⟩ hg.continuousOn
  have hz' : z ∈ Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hz.1 (by rintro rfl; exact hm.not_ge (hmax h0)),
     lt_of_le_of_ne hz.2 (by rintro rfl; exact hp.not_ge (hmax h0))⟩
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_Ioo.mem_nhds hz')
  let w (x : ℝ) := g x - q * (x-z)^2
  have hw (x : ℝ) (hx : x ∈ closedBall z r) (hx' : x ≠ z) : w x < w z := by
    have hq : 0 < q := by unfold q; positivity
    have h : g x ≤ g z := hmax (Ioo_subset_Icc_self (hs hx))
    dsimp [w]
    linarith only [h, mul_pos hq (sq_pos_of_ne_zero (sub_ne_zero.mpr hx'))]
  have hwc : ConvexOn ℝ (ball z (r+1)) (fun x => w x + c / 2 * ‖x‖ ^ 2) := by
    refine ⟨convex_ball _ _, ?_⟩
    intro x _ y _ a b ha hb hab
    have h := hf.2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [w, g, q, smul_eq_mul, Real.norm_eq_abs, sq_abs] at h ⊢
    linarith only [h, congrArg (fun s => s * c * z^2) hab]
  have hpos := Viscosity.jensen_measure_pos volume hr (lt_add_one r) hc.le
    (show (0 : ℝ) < 1 by norm_num) hwc hw
  have hfreq : ∃ᵐ x ∂volume, x ∈ Viscosity.jensenContactSet w z r 1 :=
    frequently_ae_iff.mpr hpos.ne'
  obtain ⟨x, hx', hlow⟩ := (hfreq.and_eventually ha).exists
  rw [Viscosity.mem_jensenContactSet_iff] at hx'
  obtain ⟨hx, p, _, hsup⟩ := hx'
  have ha' : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t ∈ ball z r := by
    have ht : Tendsto (fun t : ℝ => x + t) (𝓝[>] 0) (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x) (f := 𝓝[>] (0 : ℝ))).add
        nhdsWithin_le_nhds
    exact ht.eventually (isOpen_ball.mem_nhds hx)
  have hs' : ∀ᶠ t in 𝓝[>] (0 : ℝ), x - t ∈ ball z r := by
    have ht : Tendsto (fun t : ℝ => x - t) (𝓝[>] 0) (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x) (f := 𝓝[>] (0 : ℝ))).sub
        nhdsWithin_le_nhds
    exact ht.eventually (isOpen_ball.mem_nhds hx)
  obtain ⟨t, ht, ht₁, ht₂⟩ := (hlow.and (ha'.and hs')).exists
  have h₁ := hsup _ (ball_subset_closedBall ht₁)
  have h₂ := hsup _ (ball_subset_closedBall ht₂)
  simp only [w, g, q, inner_add_right, inner_sub_right] at h₁ h₂
  linarith only [ht, h₁, h₂]

variable {n : ℕ}

private theorem ae_lines {P : E n → Prop} (h : ∀ᵐ x ∂volume, P x) (d : E n) :
    ∀ᵐ x ∂volume, ∀ᵐ t : ℝ ∂volume, P (x + t • d) := by
  obtain ⟨N, hs, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have H : ∀ᵐ x ∂volume, ∀ᵐ t : ℝ ∂volume, x + t • d ∉ N := by
    apply (Measure.ae_ae_comm (p := fun x (t : ℝ) => x + t • d ∉ N) ?_).mpr
    · refine Eventually.of_forall fun t => ?_
      have ht := measurePreserving_add_right volume (t • d)
      have hn : ∀ᵐ x ∂volume, x ∉ N := ae_iff.mpr (by simpa using hz)
      exact ae_of_ae_map ht.measurable.aemeasurable (ht.map_eq.symm ▸ hn)
    · exact ((show Continuous (fun z : E n × ℝ => z.1 + z.2 • d) by fun_prop).measurable hm).compl
  exact H.mono fun x hx => hx.mono fun t ht => by_contra fun hn => ht (hs hn)

private theorem line_midpoint {f : E n → ℝ} (hf : ConvexOn ℝ univ f)
    (hcont : Continuous f) {c : ℝ} (hc : 0 < c)
    (ha : ∀ᵐ x ∂volume, ∀ d : E n, d ≠ 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c * ‖d‖^2 * t^2 < f (x+t•d) + f (x-t•d) - 2 * f x)
    (x d : E n) : c * ‖d‖^2 / 2 ≤ f (x+d) + f (x-d) - 2 * f x := by
  by_cases hd : d = 0
  · rw [hd]
    simp
    linarith
  have h' : ∀ᵐ y ∂volume, c * ‖d‖^2 / 2 ≤ f (y+d) + f (y-d) - 2 * f y := by
    filter_upwards [ae_lines ha d] with y hy
    let g (t : ℝ) := f (y + t • d)
    have hg : ConvexOn ℝ univ g := by
      refine ⟨convex_univ, ?_⟩
      intro t _ u _ a b hat hbu hab
      have he : a • (y+t•d) + b • (y+u•d) = y + (a • t + b • u) • d := by
        rw [smul_add, smul_add, add_add_add_comm, ←add_smul, hab, one_smul,
          smul_smul, smul_smul, ←add_smul, smul_eq_mul, smul_eq_mul]
      unfold g
      rw [←he]
      exact hf.2 (mem_univ (y+t•d)) (mem_univ (y+u•d)) hat hbu hab
    have ha' : ∀ᵐ s ∂volume, ∀ᶠ t in 𝓝[>] (0 : ℝ),
        c * ‖d‖^2 * t^2 < g (s+t) + g (s-t) - 2 * g s := by
      filter_upwards [hy] with s hs
      simpa only [g, add_smul, sub_smul, ←add_assoc, ←add_sub_assoc] using hs d hd
    have h := midpoint_lower hg (by unfold g; fun_prop) (by positivity) ha'
    simpa [g, sub_eq_add_neg] using h
  by_contra! hx
  have hopen : IsOpen {y | f (y+d) + f (y-d) - 2 * f y < c * ‖d‖^2 / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  exact (hopen.measure_pos volume ⟨x, hx⟩).ne' (by simpa only [not_le] using ae_iff.mp h')

/-- A uniform almost-everywhere lower bound for the second differences
of a convex function gives a global modulus of convexity. -/
theorem strong_of_ae_second {f : E n → ℝ} (hf : ConvexOn ℝ univ f)
    (hcont : Continuous f) {c : ℝ} (hc : 0 < c)
    (ha : ∀ᵐ x ∂volume, ∀ d : E n, d ≠ 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c * ‖d‖^2 * t^2 < f (x+t•d) + f (x-t•d) - 2 * f x) :
    StrongConvexOn univ (c/2) f := by
  rw [strongConvexOn_iff_convex]
  refine TauCeti.convexOn_of_midpoint convex_univ
    (ContinuousOn.upperSemicontinuousOn (by fun_prop)) ?_
  intro x _ y _
  let m := (1/2 : ℝ) • (x+y)
  let d := (1/2 : ℝ) • (x-y)
  have hp : m + d = x := by unfold m d; module
  have hm : m - d = y := by unfold m d; module
  have h := line_midpoint hf hcont hc ha m d
  rw [hp, hm] at h
  rw [midpoint_eq_smul_add, invOf_eq_inv, ←one_div]
  change f m - _ * ‖m‖^2 ≤ _
  have hp' := norm_add_sq_real m d
  have hm' := norm_sub_sq_real m d
  rw [hp] at hp'
  rw [hm] at hm'
  linarith only [h, congrArg (fun a => c * a) hp', congrArg (fun a => c * a) hm']

end Dar.Rolling
