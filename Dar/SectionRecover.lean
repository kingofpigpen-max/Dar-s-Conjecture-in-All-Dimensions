module

public import Dar.SectionDense

@[expose] public section

/-!
# Recovery of the unweighted normal bundle

The two projection factors are the components of the ambient normal
and the section normal along the vertical axis. Their ratio is the
reciprocal length of the projected normal. In particular it depends
only on the direction and is common to the entire parameter domain.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped Pointwise RealInnerProductSpace NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor

variable {n j : ℕ} {F : Frame n j} {K L M Y : ConvexBody (E n)}
  {s δ a : ℝ} {A : Set (U n)} {η : Measure (U n)}
  {f : U n × (ℝ × F.Vᗮ) → ℝ}

namespace Frame

noncomputable def scalar (F : Frame n j) (f : U n × (ℝ × F.Vᗮ) → ℝ) (u : U n)
    (z : ℝ × F.Vᗮ) : ℝ := ‖F.part u.val‖⁻¹ * f (u,z)

noncomputable def coeff (F : Frame n j) (f : U n × (ℝ × F.Vᗮ) → ℝ) (a : ℝ)
    (z : U n × F.Vᗮ) : ℝ≥0∞ := ENNReal.ofReal (F.scalar f z.1 (a,z.2))

theorem measurable_coeff (hf : Measurable f) (a : ℝ) : Measurable (F.coeff f a) := by
  unfold coeff scalar
  fun_prop

noncomputable def inverseAngle (F : Frame n j) (z : U n × E n) :=
  ENNReal.ofReal ⟪z.1.val,F.axis.val⟫⁻¹

theorem measurable_inverseAngle (F : Frame n j) : Measurable F.inverseAngle := by
  unfold inverseAngle
  fun_prop

variable [NeZero n]

theorem recover_marked (hn : 2 ≤ n) (hi : (interior (M : Set (E n))).Nonempty)
    (hs : 0 < s) (hk : M = Y+s • unitBall n) (ha : MeasurableSet A)
    (he : ∀ u ∈ A, 0 < ⟪u.val,F.axis.val⟫)
    (hin : ∀ u ∈ A, InjOn F.index (exposed M u)) :
    (joint M).restrict (Prod.fst ⁻¹' A) =
      ((F.marked M Y A 0).withDensity (F.inverseAngle ∘ F.unmark M)).map (F.unmark M) := by
  have hu := unmark_ae hn hi hs hk ha hin
  have hh : F.jacobian Y 0 * F.inverseAngle =ᵐ[(joint M).restrict (Prod.fst ⁻¹' A)] 1 := by
    filter_upwards [ae_restrict_mem (ha.preimage measurable_fst)] with z hz
    have h := he z.1 hz
    simp [jacobian,determinant,inverseAngle,← ENNReal.ofReal_mul h.le,h.ne']
  rw [marked,← mark_weighted F.measurable_mark (F.measurable_unmark M) hu
      (F.measurable_jacobian Y 0) F.measurable_inverseAngle,
    withDensity_congr_ae hh,withDensity_one,Measure.map_map (F.measurable_unmark M) F.measurable_mark,
    Measure.map_congr (show F.unmark M ∘ F.mark =ᵐ[(joint M).restrict (Prod.fst ⁻¹' A)] id from hu),
    Measure.map_id]

end Frame
namespace Site

variable [NeZero n] [NeZero j] [IsFiniteMeasure η]

theorem recover_joint (h : Site F K L A δ) (hn : 2 ≤ n) (hj : 2 ≤ j)
    (ha : a ∈ Ioo (0:ℝ) 1) (hi : (interior (M : Set (E n))).Nonempty)
    (hs : 0 < s) (hk : M = Y+s • unitBall n) (he : M = blend K L a)
    (hfull : ∀ u ∈ A, (interior (F.foot M u)).Nonempty)
    (hf : Law F K L A η 0 f) :
    (joint M).restrict (Prod.fst ⁻¹' A) =
      (((η.restrict A).prod volume).withDensity (F.coeff f a)).map (F.unmark M) := by
  have hin : ∀ u ∈ A, InjOn F.index (exposed M u) := by
    intro u hu
    rw [he]
    exact Frame.inj_blend (h.transverse u hu) ha
  have h₁ : (η.restrict A).prod (volume : Measure F.Vᗮ) =
      (η.prod volume).restrict (A ×ˢ univ) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [Frame.recover_marked hn hi hs hk h.meas h.positive hin,
    h.marked_eq hn hj ha hi hs hk he hfull le_rfl hf,
    ← withDensity_mul _ (Frame.measurable_weight hf.meas a)
      (F.measurable_inverseAngle.comp (F.measurable_unmark M)),
    h₁,← withDensity_indicator (F.measurable_zone K L h.meas a),
    ← withDensity_indicator (h.meas.prod MeasurableSet.univ)]
  congr 2
  ext p
  by_cases hu : p.1 ∈ A
  · rw [indicator_of_mem (show p ∈ A ×ˢ univ from ⟨hu,mem_univ _⟩)]
    by_cases hz : (a,p.2) ∈ F.domain K L p.1
    · rw [indicator_of_mem (show p ∈ F.zone K L A a from ⟨hu,hz⟩)]
      have hpos := h.positive _ hu
      have hp := F.direction_pos hpos
      have hr := norm_pos_iff.mpr hp.1
      simp only [Pi.mul_apply,Frame.weight,Function.comp_apply,Frame.inverseAngle,
        Frame.unmark,Frame.coeff,Frame.scalar]
      rw [← ENNReal.ofReal_mul hp.2.le,← ENNReal.ofReal_mul
        (mul_nonneg hp.2.le (hf.nonneg _ _)),F.axis_inner]
      congr 1
      field_simp [hp.2.ne']
    rw [indicator_of_notMem (show p ∉ F.zone K L A a from fun h => hz h.2)]
    simp only [Frame.coeff,Frame.scalar,hf.off _ _ hz,mul_zero,ENNReal.ofReal_zero]
  rw [indicator_of_notMem (show p ∉ F.zone K L A a from fun h => hu h.1),
    indicator_of_notMem (show p ∉ A ×ˢ univ from fun h => hu h.1)]

end Site
end Dar.Boundary.Chart
