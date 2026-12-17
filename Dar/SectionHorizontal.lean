module

public import Dar.SectionMomentBounds

/-!
# The localized horizontal block

In two horizontal directions the principal terms differ by at most the
oscillation of the original Hessians. The remaining terms are uniformly
Cauchy by compact convergence of the potentials and horizontal gradients.
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal ENNReal ContDiff

namespace Dar.Sections

open MixedDerivative

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {D : Set X} {f : X → ℝ} {G : X → X} {E : Submodule ℝ X}
  {l : Filter ι} {h : ι → ℝ} {L : ι → X ≃L[ℝ] X} {α C : ℝ}

namespace Cutoff

variable {χ : ContDiffBump (0:X)} {i j : ι} {x v w : X} {M : ℝ}

theorem Bounds.compare (q : Bounds χ E f G h L i M x) (q' : Bounds χ E f G h L j M x)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (he : v ∈ E) (he' : w ∈ E)
    {δ : ℝ} (hδ : |remainder χ (potential f h L i) v w x -
      remainder χ (potential f h L j) v w x| ≤ δ) :
    let p := fun i => partial₂ ((χ : X → ℝ) * potential f h L i) v w x
    ‖p i - p j‖ₑ ≤ ‖fderiv ℝ G (L i x) - fderiv ℝ G 0‖ₑ +
      ‖fderiv ℝ G (L j x) - fderiv ℝ G 0‖ₑ + ENNReal.ofReal δ := by
  dsimp only
  rw [q.split,q'.split,q.horizontal v he w he',q'.horizontal v he w he',
    add_sub_add_comm,← mul_sub,← inner_sub_left,← sub_apply]
  refine (eNorm_add_le _ _).trans (add_le_add ?_
    ((Real.eNorm_eq_ofReal_abs _).trans_le (ENNReal.ofReal_le_ofReal hδ)))
  let A := fderiv ℝ G (L i x) - fderiv ℝ G (L j x)
  have hA : |χ x * ⟪A v,w⟫| ≤ ‖A‖ := by
    rw [abs_mul,abs_of_nonneg χ.nonneg]
    apply (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans
    apply (abs_real_inner_le_norm _ _).trans
    rw [hw,mul_one]
    exact (A.le_opNorm _).trans (by rw [hv,mul_one])
  rw [Real.eNorm_eq_ofReal_abs]
  refine (ENNReal.ofReal_le_ofReal hA).trans ?_
  rw [ofReal_norm]
  unfold A
  rw [← sub_sub_sub_cancel_right _ _ (fderiv ℝ G 0)]
  exact eNorm_sub_le

end Cutoff

namespace Scale

variable {u : Ultrafilter ι} (s : Scale (u : Filter ι) E D f G h L α C)
include s

theorem remainder_cauchy (χ : ContDiffBump (0:X)) (hr : χ.rOut < α/8)
    {v w : X} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (he : v ∈ E) (he' : w ∈ E)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ p : ι × ι in (u : Filter ι) ×ˢ (u : Filter ι), ∀ x ∈ Cutoff.region χ,
      |Cutoff.remainder χ (potential f h L p.1) v w x -
        Cutoff.remainder χ (potential f h L p.2) v w x| ≤ δ := by
  obtain ⟨_,_,ht⟩ := s.limit
  have hk := Cutoff.compact χ
  have ho := Cutoff.subset χ E hr
  have hh := (tendstoLocallyUniformlyOn_iff_forall_isCompact (open_strip E α)).mp ht.grad _ ho hk
  have hf := (tendstoLocallyUniformlyOn_iff_forall_isCompact (open_strip E α)).mp ht.fn _ ho hk
  obtain ⟨b,hb,hχ⟩ := Cutoff.cutoff_bound χ
  let ε := δ / (3*b)
  have hε : 0 < ε := by unfold ε; positivity
  have hd := s.first hk
  have h₁ := s.slope_horizontal ⟨v,he⟩ hk
  have h₂ := s.slope_horizontal ⟨w,he'⟩ hk
  filter_upwards [hf.uniformCauchySeqOn _ (Metric.dist_mem_uniformity hε),
    hh.uniformCauchySeqOn _ (Metric.dist_mem_uniformity hε),
    hd.prod_mk hd,h₁.prod_mk h₁,h₂.prod_mk h₂] with p hF hH hp hp₁ hp₂ x hx
  let g := potential f h L p.1 - potential f h L p.2
  have hG : |g x| ≤ ε := by
    rw [show g x = potential f h L p.1 x - potential f h L p.2 x from rfl,← Real.dist_eq]
    exact le_of_lt (hF x hx)
  have hG' (z : E) (hz : ‖z.val‖ = 1)
      (h₁ : MixedDerivative.slope (potential f h L p.1) z.val x = ⟪horizontal E G h L p.1 x,z⟫)
      (h₂ : MixedDerivative.slope (potential f h L p.2) z.val x = ⟪horizontal E G h L p.2 x,z⟫) :
      |MixedDerivative.slope g z.val x| ≤ ε := by
    have hd' : MixedDerivative.slope g z.val x =
        MixedDerivative.slope (potential f h L p.1) z.val x -
        MixedDerivative.slope (potential f h L p.2) z.val x := by
      unfold g MixedDerivative.slope
      rw [fderiv_sub (hp.1 x hx).self_of_nhds.1 (hp.2 x hx).self_of_nhds.1]
      rfl
    rw [hd',h₁,h₂,← inner_sub_left]
    apply (abs_real_inner_le_norm _ _).trans
    rw [show ‖z‖ = 1 from hz,mul_one,← dist_eq_norm]
    exact le_of_lt (hH x hx)
  obtain ⟨ha,hc⟩ := hχ x hx v w hv hw
  have h₃ := Cutoff.remainder_bound χ ha (hχ x hx w v hw hv).1 hc
    (hG' ⟨v,he⟩ hv (hp₁.1 x hx) (hp₁.2 x hx)) (hG' ⟨w,he'⟩ hw (hp₂.1 x hx) (hp₂.2 x hx)) hG
  rw [show 3*b*ε = δ by unfold ε; field_simp] at h₃
  refine le_trans (le_of_eq (congrArg abs ?_)) h₃
  unfold Cutoff.remainder MixedDerivative.slope g
  rw [fderiv_sub (hp.1 x hx).self_of_nhds.1 (hp.2 x hx).self_of_nhds.1]
  simp only [Pi.sub_apply,sub_apply]
  ring

variable [MeasurableSpace X] [BorelSpace X]

theorem horizontal_cauchy (hm : SmallMean D f (fderiv ℝ G) 0)
    (χ : ContDiffBump (0:X)) (hr : χ.rOut < α/8)
    {v w : X} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (he : v ∈ E) (he' : w ∈ E) :
    let F := fun i => (χ : X → ℝ) * potential f h L i
    Tendsto (fun p : ι × ι => eLpNorm (partial₂ (F p.1) v w - partial₂ (F p.2) v w) 1 volume)
      ((u : Filter ι) ×ˢ (u : Filter ι)) (𝓝 0) := by
  intro F
  let K := Cutoff.region χ
  let r (i : ι) (x : X) := ‖fderiv ℝ G (L i x) - fderiv ℝ G 0‖ₑ
  have mr (i : ι) : Measurable (r i) :=
    (((measurable_fderiv ℝ G).comp (L i).continuous.measurable).sub measurable_const).eNorm
  have hk := Cutoff.compact χ
  have hh := s.horizontal_hessian hm hk (Cutoff.subset χ E hr)
  have hh' : Tendsto (fun p : ι × ι => (∫⁻ x in K, r p.1 x) + ∫⁻ x in K, r p.2 x)
      ((u : Filter ι) ×ˢ (u : Filter ι)) (𝓝 0) := by
    simpa only [zero_add,Function.comp_apply,K,r] using ((hh.comp (tendsto_fst (g := (u : Filter ι)))).add
      (hh.comp (tendsto_snd (f := (u : Filter ι)))))
  have hd : Tendsto (fun t : ℝ => ENNReal.ofReal t * volume K) (𝓝[>] 0) (𝓝 0) := by
    have h' : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h')
      (Or.inr (show volume K ≠ ⊤ from hk.measure_lt_top.ne))
  obtain ⟨M,_,hb⟩ := s.bounds χ hr
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hδ'⟩ := (hp.and (hd.eventually (gt_mem_nhds hε))).exists
  have ht := hh'.add_const (ENNReal.ofReal δ * volume K)
  rw [zero_add] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hδ'),hb.prod_mk hb,
    s.remainder_cauchy χ hr hv hw he he' δ hδ] with p hp' hb' hr'
  have hA := hb'.1.1
  have hB := hb'.2.1
  have hmeas := (hA.mem v w 1).aestronglyMeasurable.sub (hB.mem v w 1).aestronglyMeasurable
  have hs : Function.support (partial₂ (F p.1) v w - partial₂ (F p.2) v w) ⊆ K := by
    intro x hx
    by_contra hn
    have h : χ.rOut < dist x 0 := lt_of_not_ge (mt mem_closedBall.mpr hn)
    apply hx
    rw [Pi.sub_apply,Cutoff.outside χ _ h,Cutoff.outside χ _ h,sub_self]
  rw [← eLpNorm_restrict_eq_of_support_subset hmeas hs,
    eLpNorm_one_eq_lintegral_eNorm hmeas.restrict]
  calc
    _ ≤ ∫⁻ x in K, r p.1 x + r p.2 x + ENNReal.ofReal δ := by
      apply lintegral_mono_ae
      filter_upwards [hb'.1.2,hb'.2.2,ae_restrict_mem hk.measurableSet] with x hx hx' hxk
      exact hx.compare hx' hv hw he he' (hr' x hxk)
    _ ≤ ε := by
      rw [lintegral_add_right _ measurable_const,lintegral_const,Measure.restrict_apply_univ,
        lintegral_add_left (mr p.1)]
      exact le_of_lt hp'

end Scale
end Dar.Sections
