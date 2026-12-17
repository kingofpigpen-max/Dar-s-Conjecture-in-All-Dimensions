module

public import Dar.MixedCauchy
public import Dar.SectionSlope

@[expose] public section

/-!
# Testing the mixed entries

A Lipschitz extension permits integration by parts against tests
supported in the open ball. Uniform convergence of one directional
derivative then identifies the limit of its weak derivatives.
-/

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal ENNReal

namespace Dar.Sections

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {D D' : Set X} {f g : X → ℝ} {G G' : X → X}
  {E : Submodule ℝ X} {l : Filter ι} {h : ι → ℝ} {L : ι → X ≃L[ℝ] X}
  {α C c : ℝ}

open scoped ContDiff
variable [MeasurableSpace X] [BorelSpace X] {K : Set X} {r : ℝ}

theorem test_local {f g : X → ℝ} {M : ℝ≥0}
    (hf : LipschitzOnWith M f K) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    (hs : tsupport g ⊆ interior K) (w : X) :
    (∫ x in K, g x * lineDeriv ℝ f x w) = ∫ x in K, fderiv ℝ g x (-w) * f x := by
  obtain ⟨b,hb,he⟩ := hf.extend_real
  obtain ⟨D,hd⟩ := hg.lipschitzWith_of_hasCompactSupport hk (by simp)
  have h₁ (x : X) (hx : x ∉ interior K) : g x = 0 :=
    image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)
  have h₂ (x : X) (hx : x ∉ interior K) : fderiv ℝ g x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hx' => hx (hs (tsupport_fderiv_subset ℝ hx')))
  have hdg (x : X) : lineDeriv ℝ g x (-w) = fderiv ℝ g x (-w) :=
    (hg.differentiable (by simp) x).lineDeriv_eq_fderiv
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [h₁ x (mt (@interior_subset X _ K x) hx),zero_mul]),
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [h₂ x (mt (@interior_subset X _ K x) hx)]; simp)]
  refine Eq.trans ?_ ((hb.integral_lineDeriv_mul_eq (μ:=volume) hd hk w).trans ?_)
  · apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    dsimp only
    by_cases hx : x ∈ interior K
    · have he' : f =ᶠ[𝓝 x] b := by
        filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
        exact he hy
      rw [he'.lineDeriv_eq,mul_comm]
    · rw [h₁ x hx,zero_mul,mul_zero]
  · apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    dsimp only
    rw [hdg]
    by_cases hx : x ∈ interior K
    · rw [he (interior_subset hx)]
    · simp [h₂ x hx]

theorem uniform_one {F : ι → X → ℝ} {u : X → ℝ} (hk : IsCompact K)
    (hm : ∀ᶠ i in l, ContinuousOn (F i) K) (hu : ContinuousOn u K)
    (ht : TendstoUniformlyOn F u l K) :
    Tendsto (fun i => eLpNorm (F i - u) 1 (volume.restrict K)) l (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  have hb : Tendsto (fun d : ℝ => volume K * ENNReal.ofReal d) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul
      (ENNReal.continuous_ofReal.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0)).tendsto
      (Or.inr (hk.measure_lt_top (μ:=volume)).ne)
  obtain ⟨d,hd,he⟩ := (eventually_mem_nhdsWithin.and (hb.eventually (gt_mem_nhds hε))).exists
  filter_upwards [hm,Metric.tendstoUniformlyOn_iff.mp ht d hd] with i hi hi'
  have hg := (hi.sub hu).aestronglyMeasurable (μ:=volume) hk.measurableSet
  have hnorm : ∀ᵐ x ∂volume.restrict K, ‖(F i - u) x‖ ≤ d := by
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    simpa only [Pi.sub_apply,← dist_eq_norm,dist_comm] using (hi' x hx).le
  refine (eLpNorm_le_of_ae_bound hg hnorm).trans ?_
  simpa using le_of_lt he

theorem derivative_limit [l.NeBot] {F : ι → X → ℝ} {u : X →L[ℝ] ℝ}
    (hk : IsCompact K) {U : Set X} (hu : IsOpen U) (hs : U ⊆ K) (w : X)
    (hl : ∀ᶠ i in l, ∃ M, LipschitzOnWith M (F i) K)
    (ht : TendstoUniformlyOn F u l K)
    (hm : ∀ᶠ i in l, MemLp (fun x => lineDeriv ℝ (F i) x w) (3/2) (volume.restrict K))
    (hc : Tendsto (fun p : ι × ι => eLpNorm ((fun x => lineDeriv ℝ (F p.1) x w) -
      (fun x => lineDeriv ℝ (F p.2) x w)) (3/2) (volume.restrict K)) (l ×ˢ l) (𝓝 0)) :
    Tendsto (fun z => lineDeriv ℝ (F z.1) z.2 w) (full l (volume.restrict U)) (𝓝 (u w)) := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hk.measure_lt_top⟩
  rw [← Set.inter_eq_left.mpr hs,← Measure.restrict_restrict hu.measurableSet]
  refine identify_mixed (F:=fun i x => lineDeriv ℝ (F i) x w) hm hc hu ?_
  intro g hg hg' hgU
  have hs' := hgU.trans (interior_maximal hs hu)
  have he : (fun x => lineDeriv ℝ u x w) = fun _ => u w := by
    ext x
    rw [u.differentiableAt.lineDeriv_eq_fderiv,u.fderiv]
  have hg₁ : Continuous (fun x => fderiv ℝ g x (-w)) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨M,hM⟩ := (hg'.fderiv ℝ).exists_bound_of_continuous (hg.continuous_fderiv (by simp))
  have hM' (x : X) : ‖fderiv ℝ g x (-w)‖ ≤ M * ‖-w‖ :=
    ((fderiv ℝ g x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
  have hcont := hl.mono fun _ h => h.choose_spec.continuousOn
  have ha := uniform_one hk hcont u.continuous.continuousOn ht
  have hb := tendsto_test (hcont.mono fun _ h => h.integrableOn_compact hk)
    (u.continuous.continuousOn.integrableOn_compact hk) ha hg₁.aestronglyMeasurable hM'
  have he' := test_local u.lipschitzWith.lipschitzOnWith hg hg' hs' w
  simp only [congrFun he] at he'
  rw [he']
  refine hb.congr' ?_
  filter_upwards [hl] with i hi
  exact (test_local hi.choose_spec hg hg' hs' w).symm

end Dar.Sections
