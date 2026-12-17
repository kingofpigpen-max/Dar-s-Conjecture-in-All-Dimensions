module

public import Dar.FormPathRegularity
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# Differentiating an integral with local parameter regularity

A jointly C¹ description in arbitrary local coordinates gives a
continuous partial derivative. Compactness supplies the uniform
integrable bound on one parameter neighbourhood, including at
either endpoint of a closed interval.
-/

open Filter Set MeasureTheory
open scoped Topology

namespace Dar.Forms

noncomputable section

variable {X : Type*} [TopologicalSpace X] {J : X → ℝ → ℝ}

structure CurveRegularAt (J : X → ℝ → ℝ) (q : ℝ × X) : Prop where
  value : ContinuousAt (fun z : ℝ × X => J z.2 z.1) q
  diff : DifferentiableAt ℝ (J q.2) q.1
  slope : ContinuousAt (fun z : ℝ × X => deriv (J z.2) z.1) q

theorem curveRegularAt_of_chart {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : ℝ} {u : X} {G : ℝ × V → ℝ} {σ : X → V}
    (hσ : ContinuousAt σ u) (hG : ContDiffAt ℝ 1 G (p,σ u))
    (he : ∀ᶠ v in 𝓝 u, ∀ t : ℝ, J v t = G (t,σ v)) :
    CurveRegularAt J (p,u) := by
  have ht : Tendsto (fun z : ℝ × X => (z.1,σ z.2)) (𝓝 (p,u)) (𝓝 (p,σ u)) :=
    (continuousAt_fst.prodMk (hσ.comp (f := Prod.snd) (x := (p,u)) continuousAt_snd)).tendsto
  have hd : ∀ᶠ z : ℝ × X in 𝓝 (p,u), HasDerivAt (J z.2)
      (fderiv ℝ G (z.1,σ z.2) (1,0)) z.1 := by
    filter_upwards [ht.eventually (hG.eventually (by simp)),
      (continuousAt_snd (p := (p,u))).eventually he] with z hz hz'
    rw [funext hz']
    exact (hz.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 (σ z.2)))
  refine ⟨?_,hd.self_of_nhds.differentiableAt,?_⟩
  · refine (hG.continuousAt.comp (f := fun z : ℝ × X => (z.1,σ z.2)) (x := (p,u)) ht).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_snd (p := (p,u))).eventually he] with z hz using hz z.1
  · have hc := (hG.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply
      (continuousAt_const (y := ((1,0) : ℝ × V)))
    exact (hc.comp (f := fun z : ℝ × X => (z.1,σ z.2)) (x := (p,u)) ht).congr_of_eventuallyEq
      (hd.mono fun _ hz => hz.deriv)

variable [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem curve_integral {p : ℝ} {K s : Set X} (hK : IsCompact K) (hs : MeasurableSet s)
    (hsk : s ⊆ K) (h : ∀ u ∈ K, ∀ᶠ q in 𝓝 (p,u), CurveRegularAt J q) :
    IntegrableOn (fun u => deriv (J u) p) s μ ∧
      HasDerivAt (fun t => ∫ u in s, J u t ∂μ) (∫ u in s, deriv (J u) p ∂μ) p := by
  have hd : ContinuousOn (fun u => deriv (J u) p) K := fun u hu =>
    ((h u hu).self_of_nhds.slope.comp (f := fun x => (p,x)) (x := u)
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨B,hB⟩ := hK.bddAbove_image hd.norm
  have hv : ∀ᶠ t in 𝓝 p, ∀ u ∈ K,
      CurveRegularAt J (t,u) ∧ ‖deriv (J u) t‖ < B + 1 := by
    apply hK.eventually_forall_of_forall_eventually
    intro u hu
    have hb : ‖deriv (J u) p‖ < B+1 := lt_add_of_le_of_pos (hB (mem_image_of_mem _ hu))
      zero_lt_one
    exact (h u hu).and ((h u hu).self_of_nhds.slope.norm.eventually (gt_mem_nhds hb))
  obtain ⟨U,hU,hU',hp⟩ := mem_nhds_iff.mp hv
  have hi (t : ℝ) (ht : t ∈ U) : IntegrableOn (fun u => J u t) s μ := by
    have hc : ContinuousOn (fun u => J u t) K := fun u hu =>
      (((hU ht u hu).1.value).comp (f := fun x => (t,x)) (x := u)
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    exact (hc.integrableOn_compact hK).mono_set hsk
  have ha : ∀ᵐ u ∂μ.restrict s, u ∈ K := (ae_restrict_mem hs).mono fun _ hu => hsk hu
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t u => J u t)
    (F' := fun t u => deriv (J u) t) (hU'.mem_nhds hp)
    (Eventually.mono (hU'.mem_nhds hp) fun t ht => (hi t ht).aestronglyMeasurable)
    (hi p hp) ((hd.integrableOn_compact hK).mono_set hsk).aestronglyMeasurable
    (ha.mono fun u hu t ht => (hU ht u hu).2.le) (integrable_const (B+1))
    (ha.mono fun u hu t ht => (hU ht u hu).1.diff.hasDerivAt)

end

end Dar.Forms
