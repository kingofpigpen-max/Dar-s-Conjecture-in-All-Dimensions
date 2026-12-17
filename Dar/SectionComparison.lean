module

public import Dar.SectionRescale

@[expose] public section

/-!
# Comparison of sections under interpolation

Dilating the displacement from one support point gives an admissible
displacement from the other. Two such comparisons give a simultaneous
normalization. At matched points only the sum of the two nonnegative
heights is needed to control the displacements of both endpoints.
-/

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal ENNReal

namespace Dar.Sections

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {D D' : Set X} {f g : X → ℝ} {G G' : X → X}
  {E : Submodule ℝ X} {l : Filter ι} {h : ι → ℝ} {L : ι → X ≃L[ℝ] X}
  {α C c : ℝ}

def Fits (c : ℝ) (D : Set X) (f : X → ℝ) (D' : Set X) (g : X → ℝ) : Prop :=
  ∀ x ∈ D, c • x ∈ D' ∧ g (c • x) ≤ c * f x

theorem Profile.fits (p : Profile D f G) (hc : 0 ≤ c) (hc' : c ≤ 1) : Fits c D f D f := by
  intro x hx
  have hz := interior_subset p.inside
  refine ⟨?_,?_⟩
  · simpa only [smul_zero,add_zero] using
      p.convex.1 hx hz hc (sub_nonneg.mpr hc') (add_sub_cancel _ _)
  simpa only [smul_zero,add_zero,p.zero,smul_eq_mul,mul_zero] using
    p.convex.2 hx hz hc (sub_nonneg.mpr hc') (add_sub_cancel _ _)

theorem Fits.section (hf : Fits c D f D' g) (p : Profile D f G) (p' : Profile D' g G')
    (_hc : 0 ≤ c) (hc' : c ≤ 1) {x : X} {t : ℝ} (hx : x ∈ Q D f 0 t) :
    c • x ∈ Q D' g 0 t := by
  obtain ⟨h₁,h₂,h₃⟩ := p.mem_Q.mp hx
  rw [p'.mem_Q,← smul_neg]
  refine ⟨(hf x h₁).1,(hf _ h₂).1,(add_le_add (hf x h₁).2 (hf _ h₂).2).trans ?_⟩
  rw [← mul_add]
  exact (mul_le_of_le_one_left (add_nonneg (p.nonneg h₁) (p.nonneg h₂)) hc').trans h₃

theorem Scale.transfer (s : Scale l E D f G h L α C) (p : Profile D' g G')
    (hc : 0 < c) (hc' : c ≤ 1) (hf : Fits c D f D' g) (hg : Fits c D' g D f) :
    Scale l E D' g G' h L (α*c) (C/c) := by
  refine ⟨p,s.small,mul_pos s.inner hc,div_pos s.outer hc,?_⟩
  filter_upwards [s.round] with i hi
  refine ⟨hi.horizontal,fun x hx => ?_,fun x hx => ?_⟩
  · have hix : ‖c⁻¹ • x‖ ≤ α := by
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hc).le,inv_mul_le_iff₀ hc,mul_comm]
      exact hx
    simpa only [map_smul,smul_inv_smul₀ hc.ne'] using
      hf.section s.profile p hc.le hc' (hi.inner _ hix)
  · have he := hi.outer (c • x) (by rw [map_smul]; exact hg.section p s.profile hc.le hc' hx)
    rwa [norm_smul,Real.norm_of_nonneg hc.le,mul_comm,← le_div_iff₀ hc] at he

theorem Profile.matched_bound (p : Profile D f G) (hc : 0 < c) (hc' : c ≤ 1)
    {t : ℝ} (ht : 0 < t) {M : X ≃L[ℝ] X} (hr : Round E (Q D f 0 t) t α C M)
    {x y z : X} (hx : ‖x‖ ≤ α) (he : y + z = (2:ℝ) • x)
    (hy : c • M y ∈ D) (hy' : f (c • M y) ≤ 2*t)
    (hz : c • M z ∈ D) (hz' : f (c • M z) ≤ 2*t) : ‖y‖ ≤ 12*C/c := by
  obtain ⟨h₁,h₂,h₃⟩ := p.mem_Q.mp (hr.inner x hx)
  obtain ⟨hn,hn'⟩ := p.fits hc.le hc' _ h₂
  rw [smul_neg] at hn hn'
  have hb : f (-(c • M x)) ≤ 2*t := by
    have := hn'.trans (mul_le_of_le_one_left (p.nonneg h₂) hc')
    linarith [p.nonneg h₁]
  have eq : (1/3:ℝ) • (c • M z) + (2/3:ℝ) • (-(c • M x)) =
      -((1/3:ℝ) • (c • M y)) := by
    rw [show z = (2:ℝ) • x - y from eq_sub_iff_add_eq.mpr ((add_comm z y).trans he),
      map_sub,map_smul]
    module
  have hp := p.convex.1 hz hn (show (0:ℝ) ≤ 1/3 by norm_num)
    (show (0:ℝ) ≤ 2/3 by norm_num) (by norm_num)
  have hp' := p.convex.2 hz hn (show (0:ℝ) ≤ 1/3 by norm_num)
    (show (0:ℝ) ≤ 2/3 by norm_num) (by norm_num)
  rw [eq] at hp hp'
  simp only [smul_eq_mul] at hp'
  obtain ⟨hg,hg'⟩ := p.fits (c:=1/3) (by norm_num) (by norm_num) _ hy
  have hq : (1/3:ℝ) • (c • M y) ∈ Q D f 0 (4*t) :=
    p.mem_Q.mpr ⟨hg,hp,by linarith⟩
  have hm := hr.outer ((4:ℝ)⁻¹ • ((1/3:ℝ) • (c • y))) (by
    simp only [map_smul]; exact p.scale_Q (by norm_num) hq)
  simp only [norm_smul,Real.norm_of_nonneg hc.le,Real.norm_eq_abs] at hm
  norm_num at hm
  rw [le_div_iff₀ hc,mul_comm]
  linarith

end Dar.Sections
