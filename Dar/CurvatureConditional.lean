module

public import Dar.CurvatureSum
public import Dar.CurvatureIntegrable
public import Dar.CouplingFaces
public import Dar.RollingPatch

@[expose] public section

/-!
# Costs of conditional means on supporting faces

The marginal inequalities of the boundary decomposition exclude
exceptional points from almost every conditional measure. Each
conditional mean therefore belongs to the convex set of costs.
-/

open MeasureTheory ProbabilityTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Dar.Boundary
open Competitor Perturbed Coupling

namespace RegularPair
variable {n k : ℕ} [NeZero n] {w ε : ℝ} {K₀ L₀ K L Y : ConvexBody (E n)}
    {s t : ℝ} (P : RegularPair w ε K₀ L₀)


private theorem integral_value {V Ω : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace Ω]
    {μ : Measure Ω} {F : Ω → V →L[ℝ] V} (hF : Integrable F μ) (v : V) :
    ⟪(∫ i, F i ∂μ) v,v⟫ = ∫ i, ⟪F i v,v⟫ ∂μ := by
  have hi : Integrable (fun i => F i v) μ :=
    (ContinuousLinearMap.apply ℝ V v).integrable_comp hF
  rw [ContinuousLinearMap.integral_apply hF,real_inner_comm,← integral_inner hi]
  exact integral_congr_ae (Filter.Eventually.of_forall fun i => real_inner_comm _ _)

noncomputable def averageCurvature (Y : ConvexBody (E n)) (k : ℕ) (μ : Measure P.Index) :=
  ∫ i, curvature Y k (P.label i).2 ∂μ

theorem conditional_cost (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    (hs : 0 < s) (he : K = Y+s • unitBall n) (k : ℕ)
    {κ : Kernel P.Index P.Index} [IsMarkovKernel κ] {Λ τ : Measure P.Index} {b : ℝ≥0∞}
    (hτ : τ.map P.label = b • joint K) (hm : κ ∘ₘ Λ ≤ τ)
    (hf : ∀ᵐ i ∂Λ, ∀ᵐ j ∂κ i, ((P.label i).1,(P.label j).2) ∈ bundle K) :
    ∀ᵐ i ∂Λ,
      ((∫ j, (P.label j).2 ∂κ i),P.averageCurvature Y k (κ i)) ∈ costs K (P.label i).1 k ∧
      ∀ v, ⟪P.averageCurvature Y k (κ i) v,v⟫ =
        ∫ j, ⟪curvature Y k (P.label j).2 v,v⟫ ∂κ i := by
  subst K
  have hd : ∀ᵐ i ∂τ, DifferentiableAt ℝ (gauss Y) (P.label i).2 := by
    apply ae_of_ae_map P.label_continuous.measurable.aemeasurable (p :=
      fun z => DifferentiableAt ℝ (gauss Y) z.2)
    rw [hτ]
    exact Measure.ae_smul_measure (gauss_ae_joint hn hs hi) _
  filter_upwards [hf,Measure.ae_ae_of_ae_comp (ae_mono hm hd)] with i hface hd'
  have hz : Integrable (fun j => (P.label j).2) (κ i) :=
    P.label_continuous.snd.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hF := integrable_curvature_of_bundle hs
    (z := fun j => ((P.label i).1,(P.label j).2))
    (continuous_const.prodMk P.label_continuous.snd).measurable.aemeasurable hface k
  refine ⟨costs_integral hz hF ?_,integral_value hF⟩
  filter_upwards [hface,hd'] with j hj hdj
  exact curvature_mem hs hj hdj k

end RegularPair
end Dar.Boundary
