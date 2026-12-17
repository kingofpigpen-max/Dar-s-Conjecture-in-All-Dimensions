module

public import Dar.NormalOrder

@[expose] public section

/-!
# Densities of a coupling preserving the projected normal

Both legs of the coupling charge the same target measure. Testing
the bound on each inverse image of a set of normals separates the
part needed for the contact term from the part used on the sum.
-/

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace Dar.Over

variable {I J V W : Type*} [MeasurableSpace I] [MeasurableSpace J]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {μ ν τ : Measure I} {η : Measure J} {π : I → J} {κ ρ : Kernel I I}

noncomputable def average (κ : Kernel I I) (A : I → W) (i : I) := ∫ j, A j ∂κ i

theorem average_integrable {A : I → W} (h : Integrable A (κ ∘ₘ μ)) :
    Integrable (average κ A) μ := by
  rw [Measure.comp_eq_comp_const_apply] at h
  exact h.integral_comp

theorem average_sets {A : I → W} (h : Integrable A (κ ∘ₘ μ)) (hπ : Measurable π)
    (he : ∀ᵐ i ∂μ, ∀ᵐ j ∂κ i, π j = π i) {s : Set J} (hs : MeasurableSet s) :
    (∫ i in π ⁻¹' s, average κ A i ∂μ) = ∫ j in π ⁻¹' s, A j ∂κ ∘ₘ μ := by
  rw [← integral_indicator (hπ hs),Measure.comp_eq_comp_const_apply]
  rw [Measure.comp_eq_comp_const_apply] at h
  rw [Kernel.setIntegral_comp (hπ hs) h.integrableOn,Kernel.const_apply]
  refine integral_congr_ae (he.mono fun i hi => ?_)
  dsimp
  rw [← integral_indicator (hπ hs)]
  by_cases hu : π i ∈ s
  · rw [indicator_of_mem (show i ∈ π ⁻¹' s from hu)]
    exact integral_congr_ae (hi.mono fun j hj =>
      (indicator_of_mem (show j ∈ π ⁻¹' s from (show π j ∈ s from hj.symm ▸ hu)) A).symm)
  · rw [indicator_of_notMem (show i ∉ π ⁻¹' s from hu)]
    exact (integral_eq_zero_of_ae (hi.mono fun j hj =>
      indicator_of_notMem (show j ∉ π ⁻¹' s from (show π j ∉ s from hj.symm ▸ hu)) A)).symm

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {A : I → V →L[ℝ] V} {X U R : J → V →L[ℝ] V}

theorem average_positive (hi : Integrable A (κ ∘ₘ μ))
    (hA : ∀ᵐ i ∂κ ∘ₘ μ, (A i).IsPositive) :
    ∀ᵐ i ∂μ, (average κ A i).IsPositive := by
  filter_upwards [Measure.ae_integrable_of_integrable_comp hi,Measure.ae_ae_of_ae_comp hA] with i hh hp
  exact positive_integral hh hp

theorem average_test (hi : Integrable A (κ ∘ₘ μ)) :
    ∀ᵐ i ∂μ, ∀ x : V, ⟪average κ A i x,x⟫ = ∫ j, ⟪A j x,x⟫ ∂κ i :=
  (Measure.ae_integrable_of_integrable_comp hi).mono fun _ hi x => (test_integral hi x).symm

omit [FiniteDimensional ℝ V] in
theorem average_density (hx : Over η μ π (average κ A) X)
    (h : Integrable A (κ ∘ₘ μ)) (hπ : Measurable π)
    (he : ∀ᵐ i ∂μ, ∀ᵐ j ∂κ i, π j = π i) :
    Over η (κ ∘ₘ μ) π A X :=
  ⟨h,hx.target,fun _ hs => (hx.sets _ hs).trans (average_sets h hπ he hs)⟩

theorem dominated (hx : Over η τ π A X) (hr : Over η μ π A R)
    (hle : μ ≤ τ) (hA : ∀ᵐ i ∂τ, (A i).IsPositive) :
    ∀ᵐ u ∂η, ∀ x : V, ⟪R u x,x⟫ ≤ ⟪X u x,x⟫ := by
  apply ae_order hr.target hx.target
  intro x s hs
  rw [(hr.test x).sets s hs,(hx.test x).sets s hs]
  exact integral_mono_measure (Measure.restrict_mono subset_rfl hle)
    (ae_restrict_of_ae (hA.mono fun _ h => h.inner_nonneg_left x))
    (hx.test x).source.integrableOn

theorem contact_order (hπ : Measurable π) (hx : Over η τ π A X)
    (hu : Over η μ π A U) (hr : Over η (ρ ∘ₘ ν) π A R)
    (hle : κ ∘ₘ μ + ρ ∘ₘ ν ≤ τ) (hA : ∀ᵐ i ∂τ, (A i).IsPositive)
    (he : ∀ᵐ i ∂μ, ∀ᵐ j ∂κ i, π j = π i)
    (hcontact : ∀ᵐ i ∂μ, ∀ x : V, ⟪A i x,x⟫ ≤ ∫ j, ⟪A j x,x⟫ ∂κ i) :
    ∀ᵐ u ∂η, ∀ x : V, ⟪U u x,x⟫ + ⟪R u x,x⟫ ≤ ⟪X u x,x⟫ := by
  have hi := hx.source.mono_measure ((Measure.le_add_right le_rfl).trans hle)
  have hh : ∀ᵐ u ∂η, ∀ x : V, ⟪(U+R) u x,x⟫ ≤ ⟪X u x,x⟫ := by
    apply ae_order (hu.target.add hr.target) hx.target
    intro x s hs
    simp only [Pi.add_apply,add_apply,inner_add_left]
    rw [integral_add (hu.test x).target.integrableOn (hr.test x).target.integrableOn,
      (hu.test x).sets s hs,(hr.test x).sets s hs,(hx.test x).sets s hs]
    have hw := test_integrable (average_integrable hi) x
    have h₁ : (∫ i in π ⁻¹' s, ⟪A i x,x⟫ ∂μ) ≤ ∫ j in π ⁻¹' s, ⟪A j x,x⟫ ∂κ ∘ₘ μ := by
      rw [test_integral hi.integrableOn]
      rw [← average_sets hi hπ he hs,← test_integral (average_integrable hi).integrableOn]
      refine integral_mono_ae (hu.test x).source.integrableOn hw.integrableOn (ae_restrict_of_ae ?_)
      filter_upwards [hcontact,average_test hi] with i h₁ h₂
      exact (h₁ x).trans_eq (h₂ x).symm
    refine (add_le_add_left h₁ _).trans ?_
    rw [← integral_add_measure (test_integrable hi x).integrableOn (hr.test x).source.integrableOn,
      ← Measure.restrict_add]
    exact integral_mono_measure (Measure.restrict_mono subset_rfl hle)
      (ae_restrict_of_ae (hA.mono fun _ h => h.inner_nonneg_left x))
      (hx.test x).source.integrableOn
  simpa only [Pi.add_apply,add_apply,inner_add_left] using hh

end Dar.Over
