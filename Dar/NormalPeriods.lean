module

public import Dar.NormalPairing

@[expose] public section

/-!
# Compact control of periods on an open subset of the sphere

A single complementary form can be chosen for a given class and
cycle. Its support and the constant in the estimate do not depend
on the representative of the class.
-/

open TauCeti Bundle Module TopologicalSpace MeasureTheory Set Filter Metric exteriorPower
open scoped Manifold RealInnerProductSpace Topology ENNReal

namespace Dar.Vanishing

noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {m k l : ℕ} [Fact (finrank ℝ V = m+1)] {A : Opens (RadialSphere V)}
  (o : TauCeti.Manifold.Orientation (𝓡 m) A (Fin (k+l)))

theorem exists_compact_test (hk : 1 ≤ k) (φ : Module.Dual ℝ (singularGroup k A))
    (z : singularGroup k A) :
    ∃ ψ, compactPeriods o hk φ ψ = φ z := by
  by_cases hz : φ = 0
  · exact ⟨0,by simp [hz]⟩
  have hne := (compactPeriods_eq_zero_iff o hk φ).not.mpr hz
  obtain ⟨ψ,hψ⟩ : ∃ ψ, compactPeriods o hk φ ψ ≠ 0 := by
    by_contra! hn
    exact hne (LinearMap.ext hn)
  refine ⟨(φ z / compactPeriods o hk φ ψ) • ψ,?_⟩
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hψ]

variable [MeasurableSpace V] [BorelSpace V]

theorem normal_sphere_integral {S : Set A} (hS : IsCompact S) (g : RadialSphere V → ℝ) :
    (∫ u in Subtype.val '' S, g u ∂(volume : Measure V).toSphere) =
      ∫ u in S, g u.val ∂riemannianVolume (𝓡 m) A := by
  let μ := riemannianVolume (𝓡 m) A
  have hm : Measure.map (Subtype.val : A → RadialSphere V) (μ.restrict S) =
      (volume : Measure V).toSphere.restrict (Subtype.val '' S) := by
    rw [← riemannianVolume_sphere_eq_toSphere (n := m)]
    ext T hT
    rw [Measure.map_apply measurable_subtype_coe hT,Measure.restrict_apply hT,
      Measure.restrict_apply (measurable_subtype_coe hT),← image_preimage_inter,
      volume_image ((measurable_subtype_coe hT).inter hS.measurableSet)]
  rw [← hm]
  exact (MeasurableEmbedding.subtype_coe A.isOpen.measurableSet).integral_map _

include o in
theorem normal_period (hk : 1 ≤ k) (φ : Module.Dual ℝ (singularGroup k A))
    (z : singularGroup k A) {q : RadialSphere V → ℝ} (hq : Continuous q) (hp : ∀ u ∈ A, 0 < q u) :
    ∃ S : Set (RadialSphere V), IsCompact S ∧ S ⊆ A ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ η : closedForms (𝓡 m) A k, periods (𝓡 m) A hk η = φ →
        ENNReal.ofReal ((φ z)^2) ≤ C *
          ENNReal.ofReal (∫ u in S, q u * ‖normalVector η u‖ ^ 2 ∂(volume : Measure V).toSphere) := by
  obtain ⟨ψ,hψ⟩ := exists_compact_test o hk φ z
  obtain ⟨hc,hc'⟩ := (mem_compactlySupportedClosedForms (𝓡 m)).mp ψ.property
  let ξ : closedForms (𝓡 m) A l := ⟨ψ.val,hc'⟩
  let S := tsupport (α := EuclideanSpace ℝ (Fin m) [⋀^Fin l]→L[ℝ] ℝ) ψ.val.val
  have hS : IsCompact S := (mem_compactlySupportedForms (𝓡 m)).mp hc
  let b := fun u : A => ((k+l).choose k : ℝ) * ambientBound V k *
    (ambientBound V l * ‖normalVector ξ u.val‖)
  have hb : Continuous b := continuous_const.mul (continuous_const.mul
    ((continuousOn_iff_continuous_domRestrict.mp (normalVector_continuous ξ)).norm))
  let μ := riemannianVolume (𝓡 m) A
  obtain ⟨C,hC,h⟩ := compact_energy_estimate (μ := μ.restrict S) hS
    (hq.comp (continuous_subtype_val (p := (· ∈ A)))) (fun u => hp u.val u.property) hb
  refine ⟨Subtype.val '' S,hS.image continuous_subtype_val,
    fun _ ⟨u,_,he⟩ => he ▸ u.property,C,hC,?_⟩
  intro η hη
  have hv : φ z = ∫ u in S, density o η ξ u ∂μ := by
    rw [← hψ,← hη,compactPeriods_integral]
    exact pairing_integral o η ξ hS (density_support o η ξ)
  rw [hv,normal_sphere_integral (m := m) hS]
  let g := fun u : A => ‖normalVector η u.val‖
  have hg : Continuous g := (continuousOn_iff_continuous_domRestrict.mp
    (normalVector_continuous η)).norm
  have hi : IntegrableOn (fun u : A => q u.val * g u ^ 2) S μ :=
    ((hq.comp continuous_subtype_val).mul (hg.pow 2)).continuousOn.integrableOn_compact hS
  have hh := h g (density o η ξ)
    (ENNReal.ofReal (∫ u in S, q u.val * g u ^ 2 ∂μ)) ENNReal.ofReal_lt_top
    hg.aestronglyMeasurable
  rw [Measure.restrict_restrict_of_subset (Subset.refl S)] at hh
  apply hh
  · rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall
      fun u => mul_nonneg (hp u.val u.property).le (sq_nonneg _))]
    exact le_rfl
  · filter_upwards with u
    apply (density_bound o hk η ξ u).trans
    rw [abs_of_nonneg (show 0 ≤ g u from norm_nonneg _)]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_abs_self (b u)) (norm_nonneg _))
    unfold b
    exact le_of_eq (by ring)

end

end Dar.Vanishing
