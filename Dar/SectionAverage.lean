module

public import Dar.SectionSlope
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# Translated averages of the horizontal gradient

Differentiate the integral over a translated compact set. Its derivative
is the integral of the horizontal block of the Hessian. A mean value
estimate makes the error uniform along the translation segment.
-/

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal ENNReal

namespace Dar.Sections

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {D : Set X} {f : X → ℝ} {G : X → X} {E : Submodule ℝ X}
  {l : Filter ι} {h : ι → ℝ} {L : ι → X ≃L[ℝ] X} {α C : ℝ}

private theorem average_deriv {K A : Set X} (hk : IsCompact K) (v : E)
    (hA : ∀ x ∈ K, ∀ t ∈ Icc (-1:ℝ) 2, x+t • v.val ∈ A)
    {g : X → E} {M : ℝ≥0} (hm : LipschitzOnWith M g A) {B : X → E} (hb : Measurable B)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hd : ∀ᵐ x ∂volume, x+t • v.val ∈ A →
      HasDerivAt (fun r : ℝ => g (x+r • v.val)) (B (x+t • v.val)) t) :
    IntegrableOn (fun x => B (x+t • v.val)) K volume ∧
      HasDerivAt (fun r : ℝ => ∫ x in K, g (x+r • v.val))
        (∫ x in K, B (x+t • v.val)) t := by
  have ht' : Icc (-1:ℝ) 2 ∈ 𝓝 t :=
    Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  have hi (r : ℝ) (hr : r ∈ Icc (-1:ℝ) 2) :
      IntegrableOn (fun x => g (x+r • v.val)) K volume := by
    have hc : ContinuousOn (fun x => g (x+r • v.val)) K :=
      hm.continuousOn.comp (by fun_prop : ContinuousOn (fun x : X => x+r • v.val) K)
        (fun _ hx => hA _ hx r hr)
    exact hc.integrableOn_compact hk
  have hmeas := (hb.comp (by fun_prop : Measurable (fun x : X => x+t • v.val))).aestronglyMeasurable
    (μ := volume.restrict K)
  apply hasDerivAt_integral_of_dominated_loc_of_lip
    (bound := fun _ => (M:ℝ)*‖v‖) (F := fun r x => g (x+r • v.val)) ht'
    (Eventually.mono ht' (fun r hr => (hi r hr).aestronglyMeasurable))
    (hi t (mem_of_mem_nhds ht')) hmeas _ (integrableOn_const hk.measure_lt_top.ne)
  · filter_upwards [ae_restrict_mem hk.measurableSet,ae_restrict_of_ae hd] with x hx hd'
    exact hd' (hA _ hx _ (mem_of_mem_nhds ht'))
  filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb'
  apply le_trans (hm.dist_le_mul _ (hA x hx _ ha) _ (hA x hx _ hb'))
  rw [dist_add_left,dist_eq_norm,← sub_smul,norm_smul,dist_eq_norm]
  simp only [Real.coe_nnabs,abs_of_nonneg (by positivity : 0 ≤ (M:ℝ)*‖v‖)]
  change (M:ℝ) * (‖a-b‖ * ‖v‖) ≤ _
  exact le_of_eq (by ring)

private theorem bound_shift {K A : Set X} (v : E) {t : ℝ}
    (hv : ∀ x ∈ K, x+t • v.val ∈ A)
    (H : X → X →L[ℝ] X) (B : X →L[ℝ] X) :
    ‖∫ x in K, row E (H (x+t • v.val)) v - row E B v‖ₑ ≤
      ‖v‖ₑ * ∫⁻ z in A, ‖H z-B‖ₑ := by
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  have hs : (fun x : X => x+t • v.val) '' K ⊆ A := by
    rintro _ ⟨x,hx,rfl⟩
    exact hv x hx
  apply le_trans _ (mul_le_mul_right (lintegral_mono_set (f := fun z => ‖H z-B‖ₑ) hs) ‖v‖ₑ)
  rw [← (measurePreserving_add_right volume (t • v.val)).setLIntegral_comp_emb
    (Homeomorph.addRight (t • v.val)).measurableEmbedding,← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro x
  dsimp only [row,ContinuousLinearMap.comp_apply]
  rw [← map_sub,← sub_apply,← ofReal_norm,← ofReal_norm,← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply (E.norm_orthogonalProjectionOnto_apply_le _).trans
  rw [mul_comm]
  exact ContinuousLinearMap.le_opNorm _ _

namespace Scale
variable (s : Scale l E D f G h L α C)
include s

theorem shift_integral {K : Set X} (hk : IsCompact K) (ho : K ⊆ strip E α)
    (v : E) (hmean : SmallMean D f (fderiv ℝ G) 0) :
    Tendsto (fun i => (∫ x in K, horizontal E G h L i (x+v.val)) -
      (∫ x in K, horizontal E G h L i x) - volume.real K • row E (fderiv ℝ G 0) v) l (𝓝 0) := by
  let A := K + (fun r : ℝ => r • v.val) '' Icc (-1:ℝ) 2
  have hA : IsCompact A := hk.add (isCompact_Icc.image (by fun_prop))
  have hsub : A ⊆ strip E α := by
    rintro _ ⟨x,hx,y,⟨t,_,rfl⟩,rfl⟩
    exact mem_strip_add (ho hx) (t • v)
  have hmem (x) (hx : x ∈ K) (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 2) : x+t • v.val ∈ A :=
    ⟨_,hx,_,mem_image_of_mem _ ht,rfl⟩
  let err (i : ι) := ‖v‖ₑ * ∫⁻ z in A, ‖fderiv ℝ G (L i z)-fderiv ℝ G 0‖ₑ
  have he : Tendsto err l (𝓝 0) := by
    simpa [err] using ENNReal.Tendsto.const_mul (s.horizontal_hessian hmean hA hsub)
      (a := ‖v‖ₑ) (Or.inr (by finiteness))
  have he' : Tendsto (fun i => (err i).toReal) l (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞) ≠ ∞)).comp he
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ he'
  filter_upwards [s.lip hA,s.ae_diff hA,s.round,s.pos,he.eventually (gt_mem_nhds ENNReal.zero_lt_top)]
    with i hi ha hr hh hfin
  obtain ⟨M,hm⟩ := hi
  let B (x) := row E (fderiv ℝ G (L i x)) v
  let b := row E (fderiv ℝ G 0) v
  have hb : Measurable B := by
    have hf := (measurable_fderiv ℝ G).comp (L i).continuous.measurable
    exact (show Continuous (fun H : X →L[ℝ] X => E.orthogonalProjectionOnto (H v.val))
      by fun_prop).measurable.comp hf
  let F (t : ℝ) := (∫ x in K, horizontal E G h L i (x+t • v.val)) - t • (volume.real K • b)
  let F' (t : ℝ) := (∫ x in K, B (x+t • v.val) - b)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F (F' t) t := by
    have hg : ∀ᵐ x ∂volume, x+t • v.val ∈ A →
        HasDerivAt (fun r : ℝ => horizontal E G h L i (x+r • v.val)) (B (x+t • v.val)) t := by
      filter_upwards [(quasiMeasurePreserving_add_right volume (t • v.val)).ae ha] with x hx hx'
      exact horizontal_shift_deriv hr hh _ _ _ (hx hx')
    obtain ⟨he₁,he₂⟩ := average_deriv hk v hmem hm hb ht hg
    unfold F F'
    rw [integral_sub he₁ (integrableOn_const hk.measure_lt_top.ne),setIntegral_const]
    simpa only [one_smul] using he₂.fun_sub ((hasDerivAt_id' t).smul_const (volume.real K • b))
  have he₁ : ‖F 1 - F 0‖ ≤ (err i).toReal := by
    apply norm_image_sub_le_of_norm_deriv_le_segment_01' (fun t ht => (hd t ht).hasDerivWithinAt)
    intro t ht
    rw [← toReal_eNorm]
    apply ENNReal.toReal_mono (ne_of_lt hfin)
    exact bound_shift v (t := t) (fun x hx => hmem _ hx _
      ⟨by linarith [ht.1],by linarith [ht.2]⟩) (fun z => fderiv ℝ G (L i z)) (fderiv ℝ G 0)
  simpa only [F,b,one_smul,zero_smul,add_zero,sub_zero,sub_right_comm] using he₁

end Scale
end Dar.Sections
