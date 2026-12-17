module

public import Dar.DisintegrationPlan

@[expose] public section

/-!
# Densities of vector integrals over a projection

A finite measure is disintegrated over an arbitrary finite measure
dominating its projection. Each conditional probability is multiplied
by the Radon–Nikodym density of the projection. The resulting finite
measures represent every integrable vector field with the same fibers.
-/

open MeasureTheory ProbabilityTheory Set

namespace Dar

variable {I J W : Type*} [MeasurableSpace I] [MeasurableSpace J]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {μ : Measure I} {η : Measure J} {π : I → J} {A : I → W} {X Y : J → W}

structure Over (η : Measure J) (μ : Measure I) (π : I → J) (A : I → W) (X : J → W) : Prop where
  source : Integrable A μ
  target : Integrable X η
  sets : ∀ s, MeasurableSet s → (∫ u in s, X u ∂η) = ∫ i in π ⁻¹' s, A i ∂μ

abbrev Boundary.Density {n : ℕ} (η : Measure (Competitor.U n))
    (μ : Measure (Competitor.U n × Competitor.E n))
    (A : Competitor.U n × Competitor.E n → W) (X : Competitor.U n → W) :=
  Over η μ Prod.fst A X

namespace Over

theorem unique [SigmaFinite η] [CompleteSpace W] (hx : Over η μ π A X)
    (hy : Over η μ π A Y) : X =ᵐ[η] Y :=
  ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => hx.target.integrableOn)
    (fun _ _ _ => hy.target.integrableOn) (fun s hs _ => (hx.sets s hs).trans (hy.sets s hs).symm)

variable [IsFiniteMeasure μ] [IsFiniteMeasure η] [StandardBorelSpace I] [Nonempty I]

noncomputable def graph (μ : Measure I) (π : I → J) := μ.map (fun i => (π i,i))

instance finite_graph (μ : Measure I) [IsFiniteMeasure μ] (π : I → J) :
    IsFiniteMeasure (graph μ π) := by unfold graph; infer_instance

omit [IsFiniteMeasure μ] [StandardBorelSpace I] [Nonempty I] in
theorem graph_fst (μ : Measure I) (hπ : Measurable π) :
    (graph μ π).fst = μ.map π :=
  Measure.fst_map_prodMk hπ measurable_id

omit [IsFiniteMeasure μ] [StandardBorelSpace I] [Nonempty I] in
theorem graph_snd (μ : Measure I) (hπ : Measurable π) :
    (graph μ π).map Prod.snd = μ := by
  rw [graph,Measure.map_map measurable_snd (show Measurable (fun i => (π i,i)) from hπ.prodMk measurable_id)]
  exact Measure.map_id

noncomputable def fiber (η : Measure J) (μ : Measure I) [IsFiniteMeasure μ]
    (π : I → J) (u : J) : Measure I :=
  ENNReal.ofReal (((graph μ π).fst.rnDeriv η u).toReal) • (graph μ π).condKernel u

instance finite_fiber (η : Measure J) (μ : Measure I) [IsFiniteMeasure μ]
    (π : I → J) (u : J) : IsFiniteMeasure (fiber η μ π u) := by
  constructor
  rw [fiber,smul_apply,smul_eq_mul,measure_univ,mul_one]
  exact ENNReal.ofReal_lt_top

theorem fiber_ae (η : Measure J) [IsFiniteMeasure η] (hπ : Measurable π)
    {p : I → Prop} (hp : ∀ᵐ i ∂μ, p i) : ∀ᵐ u ∂η, ∀ᵐ i ∂fiber η μ π u, p i := by
  have h : ∀ᵐ i ∂(graph μ π).condKernel ∘ₘ (graph μ π).fst, p i := by
    rw [← Measure.snd_compProd,Measure.disintegrate]
    exact (show (graph μ π).snd = μ from graph_snd μ hπ).symm ▸ hp
  filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae η (Measure.ae_ae_of_ae_comp h)]
    with u hu
  unfold fiber
  by_cases he : (graph μ π).fst.rnDeriv η u = 0
  · simp [he]
  exact Measure.ae_smul_measure (hu he) _

omit [StandardBorelSpace I] [Nonempty I] [IsFiniteMeasure μ] [NormedSpace ℝ W] in
private theorem graph_integrable (hπ : Measurable π) (hA : Integrable A μ) :
    Integrable (fun z => A z.2) (graph μ π) := by
  have h : Integrable A ((graph μ π).map Prod.snd) := by rw [graph_snd μ hπ]; exact hA
  exact h.comp_measurable measurable_snd

omit [NormedSpace ℝ W] in
theorem fiber_integrable (η : Measure J) [IsFiniteMeasure η]
    (hπ : Measurable π) (hA : Integrable A μ) :
    ∀ᵐ u ∂η, Integrable A (fiber η μ π u) := by
  filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae η
    (graph_integrable hπ hA).condKernel_ae] with u hu
  unfold fiber
  by_cases he : (graph μ π).fst.rnDeriv η u = 0
  · simp [he]
  exact (hu he).smul_measure ENNReal.ofReal_ne_top

theorem fiber_density (hπ : Measurable π) (hac : μ.map π ≪ η) (hA : Integrable A μ) :
    Over η μ π A (fun u => ∫ i, A i ∂fiber η μ π u) := by
  have h := graph_integrable hπ hA
  have hc : (graph μ π).fst ≪ η := by rw [graph_fst μ hπ]; exact hac
  simp only [fiber,integral_smul_measure,ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  refine ⟨hA,(integrable_rnDeriv_smul_iff hc).mpr h.integral_condKernel,?_⟩
  intro s hs
  rw [setIntegral_rnDeriv_smul hc hs,
    Measure.setIntegral_condKernel_univ_right hs h.integrableOn]
  rw [graph,setIntegral_map (hs.prod MeasurableSet.univ) h.aestronglyMeasurable
    (hπ.prodMk measurable_id).aemeasurable]
  rw [show (fun i => (π i,i)) ⁻¹' (s ×ˢ univ) = π ⁻¹' s by ext; simp]

theorem exists_density (hπ : Measurable π) (hac : μ.map π ≪ η) (hA : Integrable A μ) :
    ∃ X, Over η μ π A X := ⟨_,fiber_density hπ hac hA⟩

end Over

end Dar
