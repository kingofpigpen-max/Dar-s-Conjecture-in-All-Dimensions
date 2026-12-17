module

public import Dar.GraphRecenter

@[expose] public section

/-!
# Differentiation at almost every moving center

Apply the differentiation theorem in a fixed system of horizontal
coordinates. The second differences defining the symmetric sections
commute with recentering, and the translations preserve volume.
-/

open Set ConvexBody Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor Sections

variable {n j : ℕ} [NeZero j] {e v : U j} {P : ConvexBody (E j)} {y : E j}

private def lipRegion (e : U j) (P : ConvexBody (E j)) :=
  interior (shadow e P 0) ∩ {x | ∃ C : ℝ≥0, ∃ S ∈ 𝓝 x, LipschitzOnWith C (tilt e e P 0) S}

private theorem open_lipRegion (e : U j) (P : ConvexBody (E j)) : IsOpen (lipRegion e P) := by
  apply isOpen_interior.inter
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨C,S,hS,hc⟩
  filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hS)] with z hz
  exact ⟨C,S,mem_interior_iff_mem_nhds.mp hz,hc⟩

private theorem mem_lipRegion (hi : 0 ∈ interior (shadow e P y))
    (hl : ∃ C : ℝ≥0, ∃ S ∈ 𝓝 (0:base e), LipschitzOnWith C (tilt e v P y) S) :
    project e y ∈ lipRegion e P := by
  obtain ⟨C,S,hS,hc⟩ := hl
  let R := fun z : base e => z - project e y
  have hr : Tendsto R (𝓝 (project e y)) (𝓝 0) := by
    have h : Continuous R := by unfold R; fun_prop
    simpa only [R,sub_self] using h.tendsto (project e y)
  constructor
  · rw [mem_interior_iff_mem_nhds]
    filter_upwards [hr.eventually (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp hi))]
      with z hz
    simpa only [R,add_sub_cancel] using (shadow_shift e P y (R z)).mpr hz
  refine ⟨C,R ⁻¹' S,hr hS,?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx z hz
  have h := hc.dist_le_mul (R x) hx (R z) hz
  rw [tilt_shift,tilt_shift _ _ _ _ (R z),dist_add_right] at h
  simpa only [R,sub_add_cancel,dist_sub_right] using h

private theorem lipRegion_integrable (e : U j) (P : ConvexBody (E j)) :
    LocallyIntegrableOn (fderiv ℝ (tilt e e P 0)) (lipRegion e P) volume := by
  rintro x ⟨_,C,S,hS,hc⟩
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨ball x r,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr),
    IntegrableOn.of_bound measure_ball_lt_top (measurable_fderiv ℝ _).aestronglyMeasurable
      C ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  exact norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hz) (hc.mono hb)

omit [NeZero j] in
private theorem centered_mean {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g g₀ : base e → V} (hy : (v,y) ∈ bundle P) (hp : 0 < ⟪v.val,e.val⟫)
    (hg : ∀ z, g₀ z = g (project e y + z))
    (hm : SmallMean (shadow e P 0) (height e e P 0) g (project e y)) :
    SmallMean (shadow e P y) (height e v P y) g₀ 0 := by
  intro ε hε
  filter_upwards [hm ε hε] with t ht
  rw [quarter_shift hy hp,measure_vadd,← image_vadd] at ht
  simp only [vadd_eq_add] at ht
  rw [
    ← (measurePreserving_add_left volume (project e y)).setLIntegral_comp_emb
      (Homeomorph.addLeft (project e y)).measurableEmbedding] at ht
  simpa only [show g₀ = (fun z => g (project e y+z)) from funext hg,add_zero] using ht

omit [NeZero j] in
private theorem strict_height (hy : (v,y) ∈ bundle P) (hp : 0 < ⟪v.val,e.val⟫)
    (he : exposed P v = {y}) (z : base e) (hz : z ≠ 0)
    (h₁ : project e y + z ∈ shadow e P 0) (h₂ : project e y - z ∈ shadow e P 0) :
    2 * height e e P 0 (project e y) <
      height e e P 0 (project e y+z) + height e e P 0 (project e y-z) := by
  rw [sub_eq_add_neg,shadow_shift] at h₂
  rw [shadow_shift] at h₁
  rw [height_pair hy hp h₁ h₂]
  exact lt_add_of_pos_left _ (add_pos (height_strict hp he hz h₁)
    (height_strict hp he (neg_ne_zero.mpr hz) h₂))

variable {F : Frame n j} {K L Y : ConvexBody (E n)}
  {s δ : ℝ} {A D : Set (U n)} {η : Measure (U n)}
  {f : U n × (ℝ × F.Vᗮ) → ℝ} {x : ℝ × F.Vᗮ}

set_option maxHeartbeats 600000 in
theorem Site.ae_means (h : Site F K L A δ) (hj : 2 ≤ j)
    (hs : 0 < s) (hk : K = Y+s • unitBall n) (hf : Site.Law F K L A η 0 f)
    (hm : MeasurableSet D) (hd : D ⊆ A) (hx : ∀ u ∈ D, x ∈ F.domain K L u)
    (hpos : ∀ u ∈ D, 0 < f (u,x)) :
    ∀ᵐ u ∂η, u ∈ D →
      SmallMean (F.sectionBase K L u x) (F.sectionHeight K L u x)
        (fderiv ℝ (F.sectionTilt K L u x)) 0 ∧
      SmallMean (F.sectionBase K L u x) (F.sectionHeight K L u x)
        (((fun v => F.graphPoint K L v x - F.graphPoint K L u x) '' D).indicator
          (fun _ => (1:ℝ))) 0 := by
  let P := F.sectionAt K L x
  let e := F.vertical
  let g := fun u => F.graphPoint K L u x
  have hmeas : Measurable g := F.measurable_graphPoint K L x
  have ht : MeasurableSet (g '' D) := hm.image_of_measurable_injOn hmeas
    (h.graphPoint_inj hs hk hd hx)
  have hac := h.graphPoint_ac hj hs hk hf hm hd hx hpos
  have H {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : base e → V}
      (hG : LocallyIntegrableOn G (lipRegion e P) volume) :=
    ae_of_ae_map (μ := η.restrict D) hmeas.aemeasurable
      (Filter.Eventually.filter_mono hac.ae_le (ae_smallMean (shadow_compact e P 0)
        (height_convex P 0 (vertical_self e)) (height_lower P 0 (vertical_self e))
        (open_lipRegion e P) (fun _ hz => interior_subset hz.1) hG))
  rw [← ae_restrict_iff' hm]
  filter_upwards [H (G := fderiv ℝ (tilt e e P 0)) (lipRegion_integrable e P),
    H (G := (g '' D).indicator (fun _ => (1:ℝ)))
      (((locallyIntegrable_const (1:ℝ)).indicator ht).locallyIntegrableOn _),ae_restrict_mem hm]
    with u h₁ h₂ hu
  have hp := h.positive _ (hd hu)
  have hi := h.transverse _ (hd hu)
  have hy := Frame.section_bundle hs hk hi hp (hx u hu)
  have he := Frame.section_singleton hs hk hi hp (hx u hu)
  have hh := (F.direction_pos hp).2
  have hstrict := strict_height hy hh he
  have h₀ := Frame.point_exposed hi (hx u hu)
  have ha := (Frame.mem_domain.mp (hx u hu)).1
  have hb := blend_parallel hs hk ha L
  have hd' := mul_pos (sub_pos.mpr ha.2) hs
  have hz := mem_lipRegion (Frame.shadow_inside hd' hb h₀ hp) (Frame.tilt_lip hd' hb h₀ hp)
  constructor
  · apply centered_mean hy hh _ (h₁ hz hstrict)
    intro z
    rw [Frame.sectionTilt,fderiv_tilt_shift,add_comm]
  apply centered_mean hy hh _ (h₂ hz hstrict)
  intro z
  have hm' : z ∈ (fun v => F.graphPoint K L v x - F.graphPoint K L u x) '' D ↔
      project e (F.sectionPoint K L u x) + z ∈ g '' D := by
    simp only [mem_image,sub_eq_iff_eq_add,add_comm (project e _)]
    rfl
  by_cases hv : z ∈ (fun v => F.graphPoint K L v x - F.graphPoint K L u x) '' D
  · exact (indicator_of_mem hv _).trans (indicator_of_mem (hm'.mp hv) (fun _ => (1:ℝ))).symm
  exact (indicator_of_notMem hv _).trans (indicator_of_notMem (mt hm'.mpr hv) _).symm

end Dar.Boundary.Chart
