module

public import Dar.NormalOrder

@[expose] public section

/-!
# Varying the test vector with the normal

The conditional measures are carried by fibers of the normal map.
Consequently a vector and a weight depending on the normal may be
held fixed in each conditional integral. No uniform bound is needed
when the two weighted tests are integrable.
-/

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace Dar.Over

variable {I J V : Type*} [MeasurableSpace I] [MeasurableSpace J]
  [StandardBorelSpace I] [Nonempty I] [MeasurableEq J]
  {μ ν : Measure I} {η : Measure J} {π : I → J}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure η]

theorem fiber_projection (η : Measure J) [IsFiniteMeasure η] (μ : Measure I) [IsFiniteMeasure μ]
    (hπ : Measurable π) : ∀ᵐ u ∂η, ∀ᵐ i ∂fiber η μ π u, π i = u := by
  have he : ∀ᵐ u ∂(graph μ π).fst, ∀ᵐ i ∂(graph μ π).condKernel u, π i = u := by
    apply Measure.ae_ae_of_ae_compProd (p := fun z => π z.2 = z.1)
    rw [Measure.disintegrate,graph]
    apply (ae_map_iff (show AEMeasurable (fun i => (π i,i)) μ from
      (hπ.prodMk measurable_id).aemeasurable)
      (measurableSet_eq_fun (hπ.comp measurable_snd) measurable_fst)).mpr
    exact Filter.Eventually.of_forall (fun _ => rfl)
  filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae η he] with u hu
  unfold fiber
  by_cases hh : (graph μ π).fst.rnDeriv η u = 0
  · simp [hh]
  exact Measure.ae_smul_measure (hu hh) _

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {A B : I → V →L[ℝ] V} {X : J → V →L[ℝ] V} {q : J → ℝ} {f : J → V} {b : ℝ}

theorem weighted (h : Over η μ π A X) (hπ : Measurable π) (hac : μ.map π ≪ η)
    (hi : Integrable (fun i => q (π i) * ⟪A i (f (π i)),f (π i)⟫) μ) :
    Over η μ π (fun i => q (π i) * ⟪A i (f (π i)),f (π i)⟫)
      (fun u => q u * ⟪X u (f u),f u⟫) := by
  have hv := fiber_density hπ hac hi
  have he : (fun u => q u * ⟪X u (f u),f u⟫) =ᵐ[η]
      fun u => ∫ i, q (π i) * ⟪A i (f (π i)),f (π i)⟫ ∂fiber η μ π u := by
    filter_upwards [fiber_projection η μ hπ,h.unique (fiber_density hπ hac h.source),
      fiber_integrable η hπ h.source] with u hu hx hi'
    rw [hx,← test_integral hi',← integral_const_mul]
    exact integral_congr_ae (hu.mono fun _ he => by dsimp; rw [he])
  exact ⟨hi,hv.target.congr he.symm,fun s hs =>
    (integral_congr_ae (ae_restrict_of_ae he)).trans (hv.sets s hs)⟩

theorem weighted_bound (hπ : Measurable π) (ha : Integrable A μ) (hb : Integrable B ν)
    (hd : ∀ S : Set J, MeasurableSet S → ∀ x : V,
      b * (∫ i in π ⁻¹' S, ⟪B i x,x⟫ ∂ν) ≤ ∫ i in π ⁻¹' S, ⟪A i x,x⟫ ∂μ)
    (hfa : Integrable (fun i => q (π i) * ⟪A i (f (π i)),f (π i)⟫) μ)
    (hfb : Integrable (fun i => q (π i) * ⟪B i (f (π i)),f (π i)⟫) ν)
    {S : Set J} (hS : MeasurableSet S) (hq : ∀ u ∈ S, 0 ≤ q u) :
    b * (∫ i in π ⁻¹' S, q (π i) * ⟪B i (f (π i)),f (π i)⟫ ∂ν) ≤
      ∫ i in π ⁻¹' S, q (π i) * ⟪A i (f (π i)),f (π i)⟫ ∂μ := by
  let ρ := μ.map π + ν.map π
  have hac : μ.map π ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hbc : ν.map π ≪ ρ := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  obtain ⟨X,hX⟩ := exists_density hπ hac ha
  obtain ⟨Y,hY⟩ := exists_density hπ hbc hb
  have h : ∀ᵐ u ∂ρ, ∀ x : V, ⟪(b • Y u) x,x⟫ ≤ ⟪X u x,x⟫ := by
    apply ae_order (hY.target.smul b) hX.target
    intro x s hs
    simp only [Pi.smul_apply,smul_apply,real_inner_smul_left]
    rw [integral_const_mul,(hY.test x).sets s hs,(hX.test x).sets s hs]
    exact hd s hs x
  have h₁ := hX.weighted hπ hac hfa
  have h₂ := hY.weighted hπ hbc hfb
  rw [← h₁.sets S hS,← h₂.sets S hS,← integral_const_mul]
  apply integral_mono_ae (h₂.target.integrableOn.const_mul b) h₁.target.integrableOn
  filter_upwards [ae_restrict_mem hS,ae_restrict_of_ae h] with u hu h'
  have hu' := h' (f u)
  rw [smul_apply,real_inner_smul_left] at hu'
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hu' (hq u hu)

end Dar.Over
