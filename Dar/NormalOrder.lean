module

public import Dar.NormalDensity

@[expose] public section

/-!
# Order of operator densities

Setwise inequalities on each quadratic test imply pointwise operator
inequalities outside a single null set, using a countable dense family
of tests. Disintegration also preserves positivity.
-/

open MeasureTheory Set TopologicalSpace
open scoped RealInnerProductSpace

namespace Dar.Over

variable {I J M V W : Type*} [MeasurableSpace I] [MeasurableSpace J] [MeasurableSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {μ : Measure I} {η : Measure J} {π : I → J} {ν : Measure M}

theorem pull {A : I → W} {X : J → W} (h : Over η μ π A X) (hπ : Measurable π)
    {φ : M → I} (hφ : Measurable φ) {a : ℝ} (ha : 0 ≤ a)
    (he : ν.map φ = ENNReal.ofReal a • μ) :
    Over η ν (π ∘ φ) (A ∘ φ) (fun u => a • X u) := by
  have hi : Integrable A (ν.map φ) := he.symm ▸ h.source.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hi.comp_measurable hφ,h.target.smul a,?_⟩
  intro s hs
  simp only [Function.comp_apply]
  rw [integral_smul,h.sets s hs,Set.preimage_comp,← setIntegral_map (hπ hs)
    hi.aestronglyMeasurable hφ.aemeasurable,he,Measure.restrict_smul,
    integral_smul_measure,ENNReal.toReal_ofReal ha]

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {A : I → V →L[ℝ] V} {X Y : J → V →L[ℝ] V}

omit [FiniteDimensional ℝ V] in
theorem test_integrable (hi : Integrable A μ) (x : V) :
    Integrable (fun i => ⟪A i x,x⟫) μ :=
  ((ContinuousLinearMap.apply ℝ V x).integrable_comp hi).inner_const _

theorem test_integral (hi : Integrable A μ) (x : V) :
    (∫ i, ⟪A i x,x⟫ ∂μ) = ⟪(∫ i, A i ∂μ) x,x⟫ := by
  simp_rw [real_inner_comm x]
  rw [ContinuousLinearMap.integral_apply hi,integral_inner]
  exact (ContinuousLinearMap.apply ℝ V x).integrable_comp hi

theorem test (h : Over η μ π A X) (x : V) :
    Over η μ π (fun i => ⟪A i x,x⟫) (fun u => ⟪X u x,x⟫) := by
  refine ⟨test_integrable h.source x,test_integrable h.target x,?_⟩
  intro s hs
  rw [test_integral h.source.integrableOn,test_integral h.target.integrableOn,h.sets s hs]

theorem positive_integral (hi : Integrable A μ) (hA : ∀ᵐ i ∂μ, (A i).IsPositive) :
    (∫ i, A i ∂μ).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  constructor
  · intro x y
    change ⟪(∫ i, A i ∂μ) x,y⟫ = ⟪x,(∫ i, A i ∂μ) y⟫
    rw [real_inner_comm,ContinuousLinearMap.integral_apply hi,ContinuousLinearMap.integral_apply hi,
      ← integral_inner (show Integrable (fun i => A i x) μ from
        (ContinuousLinearMap.apply ℝ V x).integrable_comp hi),
      ← integral_inner (show Integrable (fun i => A i y) μ from
        (ContinuousLinearMap.apply ℝ V y).integrable_comp hi)]
    refine integral_congr_ae (hA.mono fun i h => ?_)
    dsimp
    rw [real_inner_comm]
    exact h.isSymmetric x y
  · intro x
    rw [← test_integral hi x]
    exact integral_nonneg_of_ae (hA.mono fun _ ha => ha.inner_nonneg_left x)

theorem positive [IsFiniteMeasure μ] [IsFiniteMeasure η] [StandardBorelSpace I] [Nonempty I]
    (h : Over η μ π A X) (hπ : Measurable π) (hac : μ.map π ≪ η)
    (hA : ∀ᵐ i ∂μ, (A i).IsPositive) : ∀ᵐ u ∂η, (X u).IsPositive := by
  filter_upwards [h.unique (fiber_density hπ hac h.source),fiber_ae η hπ hA,
    fiber_integrable η hπ h.source] with u hu ha hi
  rw [hu]
  exact positive_integral hi ha

theorem ae_order (hx : Integrable X η) (hy : Integrable Y η)
    (h : ∀ x : V, ∀ s, MeasurableSet s →
      (∫ u in s, ⟪X u x,x⟫ ∂η) ≤ ∫ u in s, ⟪Y u x,x⟫ ∂η) :
    ∀ᵐ u ∂η, ∀ x : V, ⟪X u x,x⟫ ≤ ⟪Y u x,x⟫ := by
  have h' (x : V) : ∀ᵐ u ∂η, ⟪X u x,x⟫ ≤ ⟪Y u x,x⟫ :=
    ae_le_of_forall_setIntegral_le (test_integrable hx x) (test_integrable hy x)
      (fun s hs _ => h x s hs)
  filter_upwards [ae_all_iff.mpr (fun i => h' (denseSeq V i))] with u hu
  exact isClosed_property (denseRange_denseSeq V) (isClosed_le (by fun_prop) (by fun_prop)) hu

theorem order {B : I → V →L[ℝ] V} (hx : Over η μ π A X) (hy : Over η μ π B Y)
    (h : ∀ᵐ i ∂μ, ∀ x : V, ⟪A i x,x⟫ ≤ ⟪B i x,x⟫) :
    ∀ᵐ u ∂η, ∀ x : V, ⟪X u x,x⟫ ≤ ⟪Y u x,x⟫ := by
  apply ae_order hx.target hy.target
  intro x s hs
  rw [(hx.test x).sets s hs,(hy.test x).sets s hs]
  exact integral_mono_ae (hx.test x).source.integrableOn (hy.test x).source.integrableOn
    (ae_restrict_of_ae (h.mono fun _ hi => hi x))

end Dar.Over
