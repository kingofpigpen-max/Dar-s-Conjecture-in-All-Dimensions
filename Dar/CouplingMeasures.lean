module

public import Dar.CouplingBundle

@[expose] public section

/-!
# The five measures in the boundary inequality

The common index space is the product of the sphere and the Minkowski
sum. Pushing forward the five measures by the inclusion recovers the
two scaled contact measures, the shifted measure on the enlarged sum
and the two scaled boundary measures of the summands.
-/

open MeasureTheory Set ConvexBody
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary.RegularPair
open Competitor Perturbed

variable {n : ℕ} [NeZero n] {K₀ L₀ : ConvexBody (E n)} {w ε : ℝ}
  (P : RegularPair w ε K₀ L₀)

/-- All positions in the decomposition lie in the sum. -/
def carrier : Set (U n × E n) := univ ×ˢ (↑(P.K+P.L) : Set (E n))

abbrev Index := ↥P.carrier

theorem carrier_compact : IsCompact P.carrier := isCompact_univ.prod (P.K+P.L).isCompact

instance compactIndex : CompactSpace P.Index := isCompact_iff_compactSpace.mp P.carrier_compact

instance nonemptyIndex : Nonempty P.Index := by
  obtain ⟨u,hu⟩ := (NormedSpace.sphere_nonempty.mpr zero_le_one :
    (Metric.sphere (0 : E n) 1).Nonempty)
  exact ⟨⟨(⟨u,hu⟩,0),mem_univ _,P.left_in_sum (interior_subset P.originK)⟩⟩

def label : P.Index → U n × E n := Subtype.val

theorem label_continuous : Continuous P.label := continuous_subtype_val

theorem label_measurableEmbedding : MeasurableEmbedding P.label :=
  MeasurableEmbedding.subtype_coe P.carrier_compact.measurableSet

/-- Scale a measure and view it on the compact index space. -/
noncomputable def weighted (a : ℝ) (μ : Measure (U n × E n)) : Measure P.Index :=
  Measure.comap P.label (ENNReal.ofReal a • μ)

theorem weighted_finite (a : ℝ) (μ : Measure (U n × E n)) [IsFiniteMeasure μ] :
    IsFiniteMeasure (P.weighted a μ) := by
  constructor
  rw [weighted, P.label_measurableEmbedding.comap_apply, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem map_weighted (a : ℝ) {μ : Measure (U n × E n)}
    (hm : ∀ᵐ z ∂μ, z ∈ P.carrier) :
    (P.weighted a μ).map P.label = ENNReal.ofReal a • μ := by
  rw [weighted, P.label_measurableEmbedding.map_comap]
  apply Measure.restrict_eq_self_of_ae_mem
  exact Measure.ae_smul_measure (hm.mono fun z hz => ⟨⟨z,hz⟩,rfl⟩) _

/-- The denominator, effective weight and contact coefficient in the
perturbed problem. -/
noncomputable def value := T w ε K₀ L₀ P.K P.L 1

noncomputable def alpha := prefactor w ε P.K P.L / P.value

noncomputable def delta := (2*w-1)*(v P.K*v P.L)^w / P.value

noncomputable def shifted : Measure (U n × E n) :=
  (joint (Z ε (P.K+P.L))).map (unshift (σ ε (P.K+P.L)))

noncomputable def ΛK := P.weighted P.delta P.ρ

noncomputable def ΛL := P.weighted P.delta P.ξ

noncomputable def ΛD :=
  P.weighted (volume.real (Z ε (P.K+P.L) : Set (E n)))⁻¹ P.shifted

noncomputable def τK := P.weighted (P.alpha / volume.real (P.K : Set (E n))) (joint P.K)

noncomputable def τL := P.weighted (P.alpha / volume.real (P.L : Set (E n))) (joint P.L)

theorem map_ΛK (hn : 2 ≤ n) :
    P.ΛK.map P.label = ENNReal.ofReal P.delta • P.ρ :=
  P.map_weighted _ ((P.contact_left_bundle hn).mono fun _ hz =>
    ⟨mem_univ _,P.left_in_sum hz.2.1⟩)

theorem map_ΛL (hn : 2 ≤ n) :
    P.ΛL.map P.label = ENNReal.ofReal P.delta • P.ξ :=
  P.map_weighted _ ((P.contact_right_bundle hn).mono fun _ hz =>
    ⟨mem_univ _,P.right_in_sum hz.2.1⟩)

theorem map_ΛD (hn : 2 ≤ n) :
    P.ΛD.map P.label = ENNReal.ofReal (volume.real (Z ε (P.K+P.L) : Set (E n)))⁻¹ • P.shifted :=
  P.map_weighted _ ((P.sum_bundle hn).mono fun _ hz => ⟨mem_univ _,hz.1.1⟩)

theorem map_τK (hn : 2 ≤ n) :
    P.τK.map P.label = ENNReal.ofReal (P.alpha / volume.real (P.K : Set (E n))) • joint P.K :=
  P.map_weighted _ ((joint_mem hn ⟨0,P.originK⟩).mono fun _ hz => ⟨mem_univ _,P.left_in_sum hz⟩)

theorem map_τL (hn : 2 ≤ n) :
    P.τL.map P.label = ENNReal.ofReal (P.alpha / volume.real (P.L : Set (E n))) • joint P.L :=
  P.map_weighted _ ((joint_mem hn ⟨0,P.originL⟩).mono fun _ hz => ⟨mem_univ _,P.right_in_sum hz⟩)

theorem finite_ΛK (hn : 2 ≤ n) : IsFiniteMeasure P.ΛK := by
  have := joint_finite hn ⟨0,P.contacts.inside⟩
  have := isFiniteMeasure_of_le (joint P.C) (show P.ρ ≤ joint P.C by
    rw [P.split]
    exact Measure.le_add_right le_rfl)
  exact P.weighted_finite _ _

theorem finite_ΛL (hn : 2 ≤ n) : IsFiniteMeasure P.ΛL := by
  have := joint_finite hn ⟨0,P.contacts.inside⟩
  have := isFiniteMeasure_of_le (joint P.C) (show P.ξ ≤ joint P.C by
    rw [P.split]
    exact Measure.le_add_left le_rfl)
  exact P.weighted_finite _ _

theorem finite_ΛD (hn : 2 ≤ n) : IsFiniteMeasure P.ΛD := by
  have := joint_finite hn ⟨0,interior_Z_sum P.originK P.originL ε⟩
  have : IsFiniteMeasure P.shifted := by unfold shifted; infer_instance
  exact P.weighted_finite _ _

theorem finite_τK (hn : 2 ≤ n) : IsFiniteMeasure P.τK := by
  have := joint_finite hn ⟨0,P.originK⟩
  exact P.weighted_finite _ _

theorem finite_τL (hn : 2 ≤ n) : IsFiniteMeasure P.τL := by
  have := joint_finite hn ⟨0,P.originL⟩
  exact P.weighted_finite _ _

end Dar.Boundary.RegularPair
