module

public import Dar.SectionRescale
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

/-!
# First moments in the normalized variables

The enlarged section is covered by the image of a ball of fixed radius.
Changing variables in both the integral and this volume estimate cancels
the same determinant. No bound for its reciprocal is needed.
-/

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal ENNReal

namespace Dar.Sections

variable {X ι V : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {D : Set X} {f : X → ℝ} {G : X → X} {E : Submodule ℝ X}
  {l : Filter ι} {h : ι → ℝ} {L : ι → X ≃L[ℝ] X} {α C : ℝ}

def SmallMean (D : Set X) (f : X → ℝ) (g : X → V) (x : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ),
    (∫⁻ y in quarter D f x t, ‖g y - g x‖ₑ) ≤ ENNReal.ofReal ε * volume (quarter D f x t)

theorem ae_smallMean (hd : IsCompact D) (hf : ConvexOn ℝ D f) (hl : LowerSemicontinuousOn f D)
    {U : Set X} (hu : IsOpen U) (hud : U ⊆ D) {g : X → V} (hg : LocallyIntegrableOn g U volume) :
    ∀ᵐ x ∂volume, x ∈ U →
      (∀ v ≠ (0:X), x+v ∈ D → x-v ∈ D → 2*f x < f (x+v)+f (x-v)) →
      SmallMean D f g x := by
  filter_upwards [oscillation volume hd hf hl hu hud hg] with x hx hxu he ε hε
  obtain ⟨W,hw,hw'⟩ := hg x hxu
  rw [hu.nhdsWithin_eq hxu] at hw
  have hm : (fun v => x + (1/4:ℝ) • v) ⁻¹' W ∈ 𝓝 (0:X) :=
    (show Continuous (fun v => x + (1/4:ℝ) • v) by fun_prop).continuousAt.preimage_mem_nhds
      (by simpa using hw)
  filter_upwards [hx hxu he ε hε,shrink_Q hd hl he _ hm] with t ht ht'
  have hsub : quarter D f x t ⊆ W := by
    rintro _ ⟨a,⟨v,hv,rfl⟩,rfl⟩
    exact ht' hv
  have hfin : volume (quarter D f x t) ≠ ∞ :=
    (((compact_Q hd hl x t).smul (1/4:ℝ)).vadd x).measure_lt_top.ne
  have hi : IntegrableOn (fun y => g y - g x) (quarter D f x t) volume :=
    (hw'.mono_set hsub).sub (integrableOn_const hfin)
  have ht'' := ENNReal.ofReal_le_ofReal ht
  rw [ofReal_integral_norm_eq_lintegral_eNorm (f := fun y => g y - g x) hi,
    ENNReal.ofReal_mul hε.le,Measure.real_def,ENNReal.ofReal_toReal hfin] at ht''
  exact ht''

private theorem transfer (T : X ≃L[ℝ] X) (g : X → ℝ≥0∞) {K W B : Set X}
    (hk : MeasurableSet K) (h₁ : T '' K ⊆ W) (h₂ : W ⊆ T '' B) {a : ℝ≥0∞}
    (h : (∫⁻ x in W, g x) ≤ a * volume W) :
    (∫⁻ z in K, g (T z)) ≤ a * volume B := by
  let d := ENNReal.ofReal |LinearMap.det (T : X →ₗ[ℝ] X)|
  have hd : d ≠ 0 := by
    simpa only [d,LinearEquiv.coe_det] using (ENNReal.ofReal_pos.mpr (abs_pos.mpr (LinearEquiv.det T.toLinearEquiv).ne_zero)).ne'
  apply (ENNReal.mul_le_mul_iff_right hd ENNReal.ofReal_ne_top).mp
  have hj : (∫⁻ x in T '' K, g x) = d * ∫⁻ z in K, g (T z) := by
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hk
      (f' := fun _ => T.toContinuousLinearMap) (fun _ _ => T.hasFDerivAt.hasFDerivWithinAt)
      T.injective.injOn g,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rfl
  rw [← hj,mul_left_comm]
  refine (lintegral_mono_set h₁).trans (h.trans (mul_le_mul_right ?_ _))
  have he := measure_mono (μ := volume) h₂
  rw [Measure.addHaar_image_continuousLinearEquiv] at he
  exact he

omit [MeasurableSpace X] [BorelSpace X] in
theorem Round.enlarged (p : Profile D f G) {a t : ℝ} (ha : 1 ≤ a)
    {T : X ≃L[ℝ] X} (ht : Round E (Q D f 0 t) t α C T) :
    quarter D f 0 (a*t) ⊆ T '' closedBall (0:X) (a*C) := by
  rintro _ ⟨u,⟨v,hv,rfl⟩,rfl⟩
  have hh := ht.outer (T.symm (a⁻¹ • v)) (by rw [T.apply_symm_apply]; exact p.scale_Q ha hv)
  have ha' : 0 < a := zero_lt_one.trans_le ha
  rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha').le,inv_mul_le_iff₀ ha'] at hh
  refine ⟨(1/4:ℝ) • T.symm v,?_,by simp⟩
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (1/4:ℝ) ≤ 1)).trans hh

namespace Scale
variable (s : Scale l E D f G h L α C)
include s

omit [NormedSpace ℝ V] in
theorem first_moment {g : X → V} (hm : SmallMean D f g 0) {K : Set X}
    (hk : IsCompact K) (ho : K ⊆ strip E α) :
    Tendsto (fun i => ∫⁻ z in K, ‖g (L i z) - g 0‖ₑ) l (𝓝 0) := by
  obtain ⟨M,hM,hk'⟩ := hk.isBounded.subset_closedBall_lt 0 0
  obtain ⟨a,ha,hf⟩ := s.fit M hM
  let B := closedBall (0:X) (a*C)
  have hb : volume B ≠ ∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  have h₀ : 0 < a := zero_lt_one.trans_le ha
  have ht : Tendsto (fun i => a*h i) l (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,s.pos.mono fun i hi => mul_pos h₀ hi⟩
    simpa using (tendsto_nhdsWithin_iff.mp s.small).1.const_mul a
  have hg : Tendsto (fun t : ℝ => ENNReal.ofReal t * volume B) (𝓝[>] 0) (𝓝 0) := by
    have h' : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h') (Or.inr hb)
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hδ'⟩ := (hp.and (hg.eventually (gt_mem_nhds hε))).exists
  filter_upwards [ht.eventually (hm δ hδ),hf,s.round] with i hi hi' hr
  refine le_trans (transfer (L i) (fun y => ‖g y-g 0‖ₑ) hk.measurableSet ?_
    (hr.enlarged s.profile ha) hi) hδ'.le
  rintro _ ⟨z,hz,rfl⟩
  have hn : ‖z‖ ≤ M := by simpa only [mem_closedBall,dist_zero_right] using hk' hz
  exact ⟨_,⟨_,hi' z (ho hz) hn,rfl⟩,by
    change (0:X) + (1/4:ℝ) • ((4:ℝ) • L i z) = _
    rw [smul_smul,show (1/4:ℝ)*4=1 by norm_num,one_smul,zero_add]⟩

theorem horizontal_hessian (hm : SmallMean D f (fderiv ℝ G) 0) {K : Set X}
    (hk : IsCompact K) (ho : K ⊆ strip E α) :
    Tendsto (fun i => ∫⁻ z in K, ‖fderiv ℝ G (L i z) - fderiv ℝ G 0‖ₑ) l (𝓝 0) :=
  s.first_moment hm hk ho

end Scale
end Dar.Sections
