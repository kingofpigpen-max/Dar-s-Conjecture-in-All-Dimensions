module

public import Dar.SectionRows

@[expose] public section

/-!
# Convergence of the normalized horizontal rows

Horizontal entries converge by differentiation of symmetric sections.
For the other entries, integration by parts identifies the Cauchy limit.
The change from the closed ball to its interior avoids a boundary test.
-/

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal ENNReal

namespace Dar.Sections

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {D D' : Set X} {f g : X → ℝ} {G G' : X → X}
  {E : Submodule ℝ X} {l : Filter ι} {h : ι → ℝ} {L : ι → X ≃L[ℝ] X}
  {α C c : ℝ}

open MixedDerivative
variable [MeasurableSpace X] [BorelSpace X] {U : X →L[ℝ] E} {K : Set X} {r : ℝ}

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X] in
theorem full_mono {μ ν : Measure X} (h : μ ≤ ν) : full l μ ≤ full l ν := by
  intro S hS
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS (fun _ => zero_le)
    (fun _ => h _)

theorem full_mem (l : Filter ι) (hk : MeasurableSet K) :
    ∀ᶠ z in full l (volume.restrict K), z.2 ∈ K := by
  rw [full_iff]
  simp only [Measure.restrict_apply' hk]
  simp [show {x | x ∉ K} ∩ K = ∅ by ext; simp,tendsto_const_nhds]

theorem full_uniform {Y : Type*} [NormedAddCommGroup Y] {F : ι → X → Y} {u : X → Y}
    (ht : TendstoUniformlyOn F u l K) (hk : MeasurableSet K) :
    Tendsto (fun z => F z.1 z.2 - u z.2) (full l (volume.restrict K)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [full_mem l hk,(full_fst l (volume.restrict K)).eventually
    (Metric.tendstoUniformlyOn_iff.mp ht ε hε)] with z hz hi
  simpa only [dist_zero_right,← dist_eq_norm,dist_comm] using hi _ hz

def MixedCauchy (l : Filter ι) (F : ι → X → ℝ) (v w : X) (K : Set X) : Prop :=
  (∀ᶠ i in l, MemLp (partial₂ (F i) w v) (3/2) (volume.restrict K)) ∧
  Tendsto (fun p : ι × ι => eLpNorm (partial₂ (F p.1) w v - partial₂ (F p.2) w v)
    (3/2) (volume.restrict K)) (l ×ˢ l) (𝓝 0)

namespace Scale
variable (s : Scale l E D f G h L α C)
include s

theorem full_hessian (hm : SmallMean D f (fderiv ℝ G) 0) (hk : IsCompact K)
    (ho : K ⊆ strip E α) :
    Tendsto (fun z => fderiv ℝ G (L z.1 z.2)) (full l (volume.restrict K))
      (𝓝 (fderiv ℝ G 0)) := by
  apply full_tendsto (g:=fun i x => fderiv ℝ G (L i x))
  apply tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero
  apply (s.horizontal_hessian hm hk ho).congr
  intro i
  have hb := (measurable_fderiv ℝ G).comp (L i).continuous.measurable
  symm
  apply eLpNorm_one_eq_lintegral_eNorm
  exact (hb.sub (measurable_const (a := fderiv ℝ G 0))).aestronglyMeasurable

theorem full_mixed [l.NeBot] (v : E) (w : X)
    (ht : TendstoUniformlyOn (horizontal E G h L) U l (closedBall 0 r))
    (hc : MixedCauchy l (potential f h L) v.val w (closedBall 0 r)) :
    Tendsto (fun z => ⟪normalized E G h L z.1 z.2 w,v⟫) (full l (volume.restrict (ball 0 r)))
      (𝓝 ⟪U w,v⟫) := by
  let P := (InnerProductSpace.toDual ℝ E) v
  have hk := isCompact_closedBall (0:X) r
  have ha : TendstoUniformlyOn (fun i => MixedDerivative.slope (potential f h L i) v.val)
      (P.comp U) l (closedBall 0 r) := by
    apply (P.uniformContinuous.comp_tendstoUniformlyOn ht).congr
    filter_upwards [s.slope_horizontal v hk] with i hi x hx
    exact (real_inner_comm _ _).trans (hi x hx).symm
  have hd := derivative_limit hk isOpen_ball ball_subset_closedBall w
    (s.slope_lip v.val hk) ha hc.1 hc.2
  rw [real_inner_comm (v:E) (U w)]
  exact hd.congr' (s.partial_eq v w hk isOpen_ball ball_subset_closedBall)

theorem full_pure (v w : E) (hm : SmallMean D f (fderiv ℝ G) 0) (hk : IsCompact K)
    (ho : K ⊆ strip E α) (hu : U.comp E.subtypeL = row E (fderiv ℝ G 0)) :
    Tendsto (fun z => ⟪normalized E G h L z.1 z.2 w.val,v⟫) (full l (volume.restrict K))
      (𝓝 ⟪U w.val,v⟫) := by
  have ha : Continuous (fun A : X →L[ℝ] X => ⟪row E A w,v⟫) := by
    simp only [row,ContinuousLinearMap.comp_apply]
    fun_prop
  change Tendsto _ _ (𝓝 ⟪(U.comp E.subtypeL) w,v⟫)
  rw [hu]
  apply (ha.continuousAt.tendsto.comp (s.full_hessian hm hk ho)).congr'
  filter_upwards [(full_fst l (volume.restrict K)).eventually (s.round.and s.pos)] with z hz
  rw [normalized_horizontal hz.1 hz.2]
  rfl

omit s [MeasurableSpace X] [BorelSpace X] in
theorem ball_strip (E : Submodule ℝ X) (hr : r < α/8) :
    closedBall (0:X) r ⊆ strip E α := by
  intro x hx
  exact lt_of_le_of_lt ((Eᗮ.norm_orthogonalProjectionOnto_apply_le x).trans
    (mem_closedBall_zero_iff.mp hx)) hr

theorem rows [l.NeBot] (hm : SmallMean D f (fderiv ℝ G) 0) (hr : r < α/8)
    (hu : U.comp E.subtypeL = row E (fderiv ℝ G 0)) (hi : IsUnit (row E (fderiv ℝ G 0)))
    (ht : TendstoUniformlyOn (horizontal E G h L) U l (closedBall 0 r))
    (hc : ∀ (u : Finset X) (b : OrthonormalBasis u ℝ X) (i j : u),
      b i ∈ E → b j ∉ E → MixedCauchy l (potential f h L) (b i) (b j) (closedBall 0 r)) :
    RowLimit l (volume.restrict (ball 0 r)) E.subtypeL U
      (horizontal E G h L) (normalized E G h L) := by
  have hk := isCompact_closedBall (0:X) r
  have hle := full_mono (l:=l) (Measure.restrict_mono
    (ball_subset_closedBall (x:=(0:X)) (ε:=r)) (le_refl volume))
  refine ⟨hu.symm ▸ hi,(full_uniform ht hk.measurableSet).mono_left hle,?_⟩
  let e := stdOrthonormalBasis ℝ E
  obtain ⟨u,b,hb⟩ := adapted e
  apply entries_tendsto e b
  intro i j
  by_cases he : b i ∈ E
  · exact (s.full_pure (e j) ⟨b i,he⟩ hm hk (ball_strip E hr) hu).mono_left hle
  obtain ⟨k,hk'⟩ := hb j
  have hm' := hc u b k i (hk'.symm ▸ (e j).property) he
  rw [hk'] at hm'
  exact s.full_mixed (e j) (b i) ht hm'

end Scale
end Dar.Sections
