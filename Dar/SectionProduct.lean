module

public import Dar.SectionMarked
public import Dar.ChartIntegral
public import Dar.ChartRect

@[expose] public section

/-!
# Product representation of the marked surface measure

First work over a parameter simplex common to all the normals in
question. There the section identity is valid on every rectangle.
The countable covering and the relative interior theorem recover the
whole measure on the chart.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped Pointwise RealInnerProductSpace NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor

variable {n j : ℕ} {F : Frame n j} {K L M Y : ConvexBody (E n)}
  {s t δ a : ℝ} {A D : Set (U n)} {η : Measure (U n)}
  {f : U n × (ℝ × F.Vᗮ) → ℝ}

namespace Frame

noncomputable def zone (F : Frame n j) (K L : ConvexBody (E n)) (A : Set (U n)) (a : ℝ) :=
  {p : U n × F.Vᗮ | p.1 ∈ A ∧ (a,p.2) ∈ F.domain K L p.1}

theorem zone_eq (F : Frame n j) (K L : ConvexBody (E n)) (A : Set (U n)) (a : ℝ) :
    F.zone K L A a =
      ⋃ i, (A ∩ F.cells K L i) ×ˢ (Prod.mk a ⁻¹' Cell.region (ℝ × F.Vᗮ) i) := by
  ext p
  simp only [zone,mem_ofPred_eq,cells_cover,mem_iUnion,mem_prod,mem_inter_iff,mem_preimage,
    and_assoc,exists_and_left]

theorem measurable_zone (F : Frame n j) (K L : ConvexBody (E n)) (hA : MeasurableSet A) (a : ℝ) :
    MeasurableSet (F.zone K L A a) := by
  rw [zone_eq]
  exact MeasurableSet.iUnion fun i => (hA.inter (F.measurable_cells K L i)).prod
    (((Cell.isOpen _ i).measurableSet).preimage (measurable_const.prodMk measurable_id))

noncomputable def weight (F : Frame n j) (f : U n × (ℝ × F.Vᗮ) → ℝ) (a : ℝ)
    (p : U n × F.Vᗮ) :=
  ENNReal.ofReal ⟪(F.direction p.1).val,F.vertical.val⟫ * ENNReal.ofReal (f (p.1,a,p.2))

theorem measurable_weight (hf : Measurable f) (a : ℝ) :
    Measurable (F.weight f a) := by
  have h : Measurable (fun v : U j => ⟪v.val,F.vertical.val⟫) :=
    (show Continuous (fun v : U j => ⟪v.val,F.vertical.val⟫) by fun_prop).measurable
  exact (h.comp (F.measurable_direction.comp measurable_fst)).ennreal_ofReal.mul
    (hf.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).ennreal_ofReal

end Frame
namespace Site

theorem mass_rect (h : Site F K L A δ) (hf : Law F K L A η t f)
    {q : F.Vᗮ} (hD : MeasurableSet D) (hDA : D ⊆ A)
    (hz : ∀ u ∈ D, (a,q) ∈ F.domain K L u) :
    mass (F.body (blend K L a) q + t • unitBall j) F.vertical
      (F.represented (blend K L a) D q) =
      ∫⁻ u in D, F.weight f a (u,q) ∂η := by
  have h' := h.subset hD hDA
  have hr : D ⊆ F.reaches (blend K L a) q :=
    fun u hu => (F.foot_mem _ u _).mp (interior_subset (Frame.mem_domain.mp (hz u hu)).2)
  have hrep : ChartRep η F.direction D (areaMeasure (j-1) (F.sectionAt K L (a,q) + t • unitBall j))
      (fun u => f (u,a,q)) :=
    fun B hB hBD => hf.rep _ B hB (hBD.trans hDA) (fun u hu => hz u (hBD hu))
  let l := fun v : U j => ⟪v.val,F.vertical.val⟫
  have hl : Continuous l := by unfold l; fun_prop
  have hInt : Integrable l (areaMeasure (j-1) (F.sectionAt K L (a,q)+t • unitBall j)) :=
    hl.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpos : 0 ≤ᵐ[(areaMeasure (j-1) (F.sectionAt K L (a,q)+t • unitBall j)).restrict
      (F.direction '' D)] l := by
    filter_upwards [ae_restrict_mem h'.image] with v hv
    obtain ⟨u,hu,rfl⟩ := hv
    exact (F.direction_pos (h'.positive u hu)).2.le
  rw [Frame.represented,inter_eq_self_of_subset_left hr]
  exact (ofReal_integral_eq_lintegral_ofReal hInt.integrableOn hpos).trans
    (hrep.integral F.measurable_direction (hf.meas.comp (measurable_id.prodMk measurable_const))
      hD Subset.rfl hl.measurable.ennreal_ofReal)

variable [NeZero n] [NeZero j]

theorem marked_eq [IsFiniteMeasure η] (h : Site F K L A δ) (hn : 2 ≤ n) (hj : 2 ≤ j)
    (ha : a ∈ Ioo (0:ℝ) 1) (hi : (interior (M : Set (E n))).Nonempty)
    (hs : 0 < s) (hk : M = Y+s • unitBall n) (he : M = blend K L a)
    (hfull : ∀ u ∈ A, (interior (F.foot M u)).Nonempty)
    (ht : 0 ≤ t) (hf : Law F K L A η t f) :
    F.marked M Y A t =
      ((η.prod volume).restrict (F.zone K L A a)).withDensity (F.weight f a) := by
  let := Frame.marked_finite hn hi hs hk h.meas h.lower h.pos t
  rw [Frame.zone_eq]
  refine chart_rect η volume (F.marked M Y A t)
    (fun i => A ∩ F.cells K L i) (fun i => Prod.mk a ⁻¹' Cell.region (ℝ × F.Vᗮ) i)
    (F.weight f a) (fun i => h.meas.inter (F.measurable_cells K L i))
    (fun i => (Cell.isOpen _ i).measurableSet.preimage (measurable_const.prodMk measurable_id))
    (Frame.measurable_weight hf.meas a) ?_ ?_
  · rw [← Frame.zone_eq]
    filter_upwards [Frame.marked_inside hn hi hs hk h.meas hfull t] with z hz
    exact ⟨hz.1,Frame.mem_domain.mpr ⟨ha,by rw [he] at hz; exact hz.2⟩⟩
  intro i D E hD hE hd he'
  have hDA := hd.trans inter_subset_left
  rw [Frame.marked_rect hn hj hi hs hk ht h.lower h.pos h.proj hD hDA hE]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hE] with q hq
  rw [he]
  exact h.mass_rect hf hD hDA fun u hu => (F.cells_cover K L u _).mpr ⟨i,(hd hu).2,he' hq⟩

end Site
end Dar.Boundary.Chart
