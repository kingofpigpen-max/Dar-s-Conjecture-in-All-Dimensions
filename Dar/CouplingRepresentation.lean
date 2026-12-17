module

public import Dar.CouplingEnvelope

@[expose] public section

/-!
# Representation by two joint measures

The majorant vanishes on negative costs. Hence a dominated linear
functional is positive in each component. Its value on a common
nonnegative cost of the target alone gives the marginal bound.
-/

open MeasureTheory Set
open scoped CompactlySupported

namespace Dar.Coupling

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

noncomputable def pack {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (f : Y → ℝ) (hf : Continuous f) : C_c(Y,ℝ) :=
  ⟨⟨f,hf⟩,HasCompactSupport.of_compactSpace _⟩

noncomputable def total (μ : Measure X) [IsFiniteMeasure μ] : C_c(X,ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x ∂μ
  map_add' f g := integral_add (integrable μ f.continuous) (integrable μ g.continuous)
  map_smul' c f := integral_const_mul c f

theorem le_of_tests (μ τ : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure τ]
    (h : ∀ f : C_c(X,ℝ), 0 ≤ f → (∫ x, f x ∂μ) ≤ ∫ x, f x ∂τ) : μ ≤ τ := by
  let R := PositiveLinearMap.mk₀ (total τ - total μ) (fun f hf => sub_nonneg.mpr (h f hf))
  let ν := RealRMK.rieszMeasure R
  have he : μ + ν = τ := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    have hv : (∫ x, f x ∂ν) = (∫ x, f x ∂τ) - (∫ x, f x ∂μ) :=
      RealRMK.integral_rieszMeasure R f
    rw [integral_add_measure (f := fun x => f x) (integrable μ f.continuous) (integrable ν f.continuous),hv,
      add_sub_cancel]
  exact (Measure.le_add_right le_rfl).trans_eq he

variable [Nonempty X]

/-- Representation of a dominated functional by a pair of measures. -/
theorem represent (τ : Measure X) [IsFiniteMeasure τ] (F : Pair X →ₗ[ℝ] ℝ)
    (h : ∀ f, F f ≤ upper τ f) :
    ∃ π η : Measure (X × X), IsFiniteMeasure π ∧ IsFiniteMeasure η ∧
      π.map Prod.snd + η.map Prod.snd ≤ τ ∧
      ∀ f : Pair X, (∫ z, f.1 z ∂π) + (∫ z, f.2 z ∂η) = F f := by
  have hp : ∀ f : Pair X, 0 ≤ f → 0 ≤ F f := by
    intro f hf
    have hn := (h (-f)).trans_eq (upper_nonpos τ _
      ⟨fun x => neg_nonpos.mpr (hf.1 x),fun x => neg_nonpos.mpr (hf.2 x)⟩)
    rwa [map_neg,neg_nonpos] at hn
  let A := PositiveLinearMap.mk₀ (F.comp (LinearMap.inl ℝ _ _))
    (fun f hf => hp (f,0) ⟨hf,le_rfl⟩)
  let B := PositiveLinearMap.mk₀ (F.comp (LinearMap.inr ℝ _ _))
    (fun f hf => hp (0,f) ⟨le_rfl,hf⟩)
  let π := RealRMK.rieszMeasure A
  let η := RealRMK.rieszMeasure B
  have he (f : Pair X) : (∫ z, f.1 z ∂π) + (∫ z, f.2 z ∂η) = F f := by
    have h1 : (∫ z, f.1 z ∂π) = F (f.1,0) := RealRMK.integral_rieszMeasure A f.1
    have h2 : (∫ z, f.2 z ∂η) = F (0,f.2) := RealRMK.integral_rieszMeasure B f.2
    rw [h1,h2,← map_add]
    simp
  refine ⟨π,η,inferInstance,inferInstance,?_,he⟩
  apply le_of_tests
  intro g hg
  let b := pack (fun z : X × X => g z.2) (g.continuous.comp continuous_snd)
  have hc : ∀ x : X, cap (b,b) x ≤ g x :=
    fun x => envelope_le (hg x) (fun _ => le_rfl) (fun _ => le_rfl)
  rw [integral_add_measure (f := fun x => g x) (integrable _ g.continuous) (integrable _ g.continuous),
    integral_map (f := fun x => g x) measurable_snd.aemeasurable g.continuous.aestronglyMeasurable,
    integral_map (f := fun x => g x) measurable_snd.aemeasurable g.continuous.aestronglyMeasurable]
  exact (he (b,b)).trans_le ((h (b,b)).trans (integral_mono
    (integrable τ (continuous_cap _)) (integrable τ g.continuous) hc))

end Dar.Coupling
