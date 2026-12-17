module

public import Dar.SectionContact

@[expose] public section

/-!
# From estimates in three sections to the inverse midpoint identity
-/

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal ENNReal

namespace Dar.Sections

variable {X ι : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] {D D' : Set X} {f g : X → ℝ} {G G' : X → X}
  {E : Submodule ℝ X} {l : Filter ι} {h : ι → ℝ} {L : ι → X ≃L[ℝ] X}
  {α C c : ℝ}

namespace Contact

variable {Y : Type*} {p q r : Contact X Y} {B : Set Y}
variable [MeasurableSpace X] [BorelSpace X] {t : ℝ} {u : Ultrafilter ι}

def CauchyLaw (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (u : Ultrafilter ι) : Prop :=
  ∀ {D : Set X} {f : X → ℝ} {G : X → X} {E : Submodule ℝ X}
    {h : ι → ℝ} {L : ι → X ≃L[ℝ] X} {α C t : ℝ},
    Scale (u : Filter ι) E D f G h L α C → SmallMean D f (fderiv ℝ G) 0 →
    0 < t → t < α/8 → ∀ (a : Finset X) (b : OrthonormalBasis a ℝ X) (i j : a),
    b i ∈ E → b j ∉ E → MixedCauchy (u : Filter ι) (potential f h L) (b i) (b j) (closedBall 0 t)

theorem Regular.rows (hp : Regular p E) (hc : CauchyLaw X u)
    (s : Scale (u : Filter ι) E p.domain p.height p.gradient h L α C)
    (ht : 0 < t) (ht' : t < α/8) :
    ∃ U : X →L[ℝ] E, U.comp E.subtypeL = p.block E ∧
    RowLimit (u : Filter ι) (volume.restrict (ball 0 t)) E.subtypeL U
      (horizontal E p.gradient h L) (normalized E p.gradient h L) := by
  obtain ⟨U,hu,hU⟩ := s.limit_row hp.mean
  exact ⟨U,hu,s.rows hp.mean ht' hu hp.unit
    (hU _ (isCompact_closedBall _ _) (Scale.ball_strip E ht')) (hc s hp.mean ht ht')⟩

set_option maxHeartbeats 600000 in
theorem midpoint_inverse (hc : CauchyLaw X u) (hp : Regular p E) (hq : Regular q E) (hr : Regular r E)
    (hd : Dense p B) (ha : Aligned B E p q r)
    (hv : Compare B p.point q.point) (hw : Compare B p.point r.point)
    (sp : Scale (u : Filter ι) E p.domain p.height p.gradient h L α C)
    (sq : Scale (u : Filter ι) E q.domain q.height q.gradient h L α C)
    (sr : Scale (u : Filter ι) E r.domain r.height r.gradient h L α C)
    (ht : 0 < t) (ht' : t < α/8)
    (he : ∀ᶠ i in (u : Filter ι), Enters (closedBall 0 (t/2)) (ball 0 t) B p q (L i) ∧
      Enters (closedBall 0 (t/2)) (ball 0 t) B p r (L i)) :
    (p.block E).inverse = midpoint ℝ (q.block E).inverse (r.block E).inverse := by
  let J := closedBall (0:X) (t/2)
  have hj : J ⊆ ball (0:X) t := closedBall_subset_ball (by linarith)
  have hjc := isCompact_closedBall (0:X) (t/2)
  have hfull := hd.full_at sp hjc ((hj.trans ball_subset_closedBall).trans (Scale.ball_strip E ht'))
  obtain ⟨y,hy⟩ := hd.zero
  let : Nonempty Y := ⟨y⟩
  obtain ⟨U,hU,hu⟩ := hp.rows hc sp ht ht'
  obtain ⟨V,hV,hv'⟩ := hq.rows hc sq ht ht'
  obtain ⟨W,hW,hw'⟩ := hr.rows hc sr ht ht'
  rw [← hU,← hV,← hW]
  have hm : ∀ᶠ x in 𝓝 (0:X), ∀ T ∈ 𝓝 x, 0 < (volume.restrict J) T := by
    filter_upwards [ball_mem_nhds (0:X) (show 0 < t/2 by linarith)] with x hx T hT
    rw [Measure.restrict_apply' hjc.measurableSet]
    exact volume.measure_pos_of_mem_nhds (inter_mem hT
      (mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall))
  exact midpoint_of_rows (r:=fun i => matched B p.point q.point (L i))
    (s:=fun i => matched B p.point r.point (L i)) hm hu hv' hw'
    (hv.transfer measurableSet_ball hfull (he.mono fun _ h => h.1) hjc.measurableSet)
    (hw.transfer measurableSet_ball hfull (he.mono fun _ h => h.2) hjc.measurableSet)
    (full_mono (Measure.restrict_mono hj le_rfl)) (hfull.mono fun _ h' => ha.normalized_at h' h)

end Contact
end Dar.Sections
