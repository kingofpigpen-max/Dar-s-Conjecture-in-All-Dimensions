module

public import Dar.AnnulusMeasure

@[expose] public section

/-!
# Integrability and null sets in the radial coordinates

On a compact radial band separated from zero both the Jacobian
and its reciprocal are bounded.
-/

open MeasureTheory Metric Convex ConvexBody Filter Set Topology
open scoped Pointwise ENNReal RealInnerProductSpace

namespace Dar.Boundary

open Competitor

noncomputable section

variable {n : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {a b s : ℝ}

namespace RadialParameter

variable (P : RadialParameter K) (hn : 2 ≤ n) (hi : (0:E n) ∈ interior (K : Set (E n)))
  (ha : 0 < a) {g : E n → ℝ}

omit [NeZero n] in
theorem base_ae (K : ConvexBody (E n)) (a b : ℝ) :
    ∀ᵐ p ∂base K a b, p ∈ frontier (K : Set (E n)) ×ˢ Icc a b := by
  exact (Measure.quasiMeasurePreserving_fst.ae (ae_frontier K)).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))

include hi ha in
theorem positive {p : E n × ℝ} (hp : p ∈ frontier (K : Set (E n)) ×ˢ Icc a b) :
    0 < P.jac p := by
  have h := P.scale_pos _ hp.1
  have ht := ha.trans_le hp.2.1
  rw [jac,P.height_eq _ hp.1]
  exact mul_pos (mul_pos (normal_inner_pos hi hp.1) (pow_pos h _)) (pow_pos ht _)

include hn hi ha in
theorem ae_iff {p : E n → Prop} (hp : MeasurableSet {y | p y}) :
    (∀ᵐ y ∂volume.restrict (P.band a b), p y) ↔
      ∀ᵐ q ∂base K a b, p (P.push q) := by
  rw [← P.transport hn hi ha,ae_map_iff P.push_cont.measurable.aemeasurable hp,
    ae_withDensity_iff P.jac_cont.measurable.ennreal_ofReal]
  refine ⟨fun h => ?_,fun h => h.mono fun _ hx _ => hx⟩
  filter_upwards [h,base_ae K a b] with x hx hm using
    hx (ENNReal.ofReal_pos.mpr (P.positive hi ha hm)).ne'

theorem weighted_of_integrable (hg : Integrable (g ∘ P.push) (base K a b)) :
    Integrable (fun p => P.jac p * g (P.push p)) (base K a b) := by
  obtain ⟨C,hC⟩ := ((K.isCompact.of_isClosed_subset isClosed_frontier K.isClosed.frontier_subset).prod (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn
    P.jac_cont.continuousOn
  exact hg.bdd_mul P.jac_cont.aestronglyMeasurable ((base_ae K a b).mono fun x hx => hC x hx)

include hi ha in
theorem integrable_of_weighted (hg : Integrable (fun p => P.jac p * g (P.push p)) (base K a b)) :
    Integrable (g ∘ P.push) (base K a b) := by
  have hc : ContinuousOn (fun p => (P.jac p)⁻¹) (frontier (K : Set (E n)) ×ˢ Icc a b) :=
    P.jac_cont.continuousOn.inv₀ fun p hp => (P.positive hi ha hp).ne'
  obtain ⟨C,hC⟩ := ((K.isCompact.of_isClosed_subset isClosed_frontier K.isClosed.frontier_subset).prod isCompact_Icc).exists_bound_of_continuousOn hc
  have h := hg.bdd_mul P.jac_cont.measurable.inv.aestronglyMeasurable
    ((base_ae K a b).mono fun x hx => hC x hx)
  refine h.congr ?_
  filter_upwards [base_ae K a b] with x hx using inv_mul_cancel_left₀ (P.positive hi ha hx).ne' _

include hn hi ha in
theorem integrable_iff (hg : AEStronglyMeasurable g (volume.restrict (P.band a b))) :
    IntegrableOn g (P.band a b) ↔ Integrable (g ∘ P.push) (base K a b) := by
  rw [← P.transport hn hi ha] at hg
  rw [IntegrableOn,← P.transport hn hi ha,
    integrable_map_measure hg P.push_cont.measurable.aemeasurable,
    integrable_withDensity_iff P.jac_cont.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine Iff.trans (integrable_congr ?_) ⟨P.integrable_of_weighted hi ha,P.weighted_of_integrable⟩
  filter_upwards [base_ae K a b] with p hp
  rw [Function.comp_apply,ENNReal.toReal_ofReal (P.positive hi ha hp).le,mul_comm]

include hn hi ha in
theorem integral (hg : IntegrableOn g (P.band a b)) :
    Integrable (g ∘ P.push) (base K a b) ∧
      (∫ y in P.band a b, g y) = ∫ x, (∫ t in Icc a b, P.jac (x,t) * g (P.push (x,t))) ∂surf K := by
  let := surf_finite hn ⟨0,hi⟩
  have h := (P.integrable_iff hn hi ha hg.aestronglyMeasurable).mp hg
  refine ⟨h,?_⟩
  have hm := hg.aestronglyMeasurable
  rw [← P.transport hn hi ha] at hm
  rw [← P.transport hn hi ha,integral_map P.push_cont.measurable.aemeasurable hm,
    integral_withDensity_eq_integral_toReal_smul P.jac_cont.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine Eq.trans (integral_congr_ae ?_) (integral_prod _ (P.weighted_of_integrable h))
  filter_upwards [base_ae K a b] with p hp
  rw [ENNReal.toReal_ofReal (P.positive hi ha hp).le,smul_eq_mul]

end RadialParameter

end

end Dar.Boundary
