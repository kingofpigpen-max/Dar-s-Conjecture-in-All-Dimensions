module

public import Dar.AreaComparison
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

/-!
# Splitting the inherited surface area of a cap

The density of the first contact measure relative to the whole surface
area is fixed throughout the construction. Restrict it to the inherited
area measure of a cap, without any regularity assumption on the density.
Domination by the original area makes continuous approximation uniform
over all the caps.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace Dar.Cut
open Competitor

variable {n : ℕ} {σ μ ν A B : Measure (U n)}

/-- Transport a share of the area measure to an inherited part. -/
noncomputable def share (σ μ A : Measure (U n)) := A.withDensity (μ.rnDeriv σ)

theorem share_add [IsFiniteMeasure σ] [IsFiniteMeasure μ]
    (hμ : μ ≤ σ) (h : A + B = σ) : share σ μ A + share σ μ B = μ := by
  have : μ.HaveLebesgueDecomposition σ := Measure.haveLebesgueDecomposition_of_finiteMeasure
  rw [share,share,← withDensity_add_measure,h,
    Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le hμ)]

theorem share_sum [IsFiniteMeasure σ] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : σ = μ + ν) (ha : A ≤ σ) : share σ μ A + share σ ν A = A := by
  rw [share, share, ← withDensity_add_left (Measure.measurable_rnDeriv μ σ)]
  have he : μ.rnDeriv σ + ν.rnDeriv σ =ᵐ[σ] (1 : U n → ENNReal) := by
    exact (Measure.rnDeriv_add' μ ν σ).symm.trans (by rw [← h]; exact Measure.rnDeriv_self σ)
  rw [withDensity_congr_ae (he.filter_mono (Measure.absolutelyContinuous_of_le ha).ae_le),
    withDensity_one]

theorem share_le [IsFiniteMeasure σ] [IsFiniteMeasure μ]
    (hμ : μ ≤ σ) (ha : A ≤ σ) : share σ μ A ≤ μ := by
  have : IsFiniteMeasure A := isFiniteMeasure_of_le σ ha
  have h := share_add hμ (show A + (σ - A) = σ by rw [add_comm,Measure.sub_add_cancel_of_le ha])
  exact le_trans (Measure.le_add_right le_rfl) h.le

noncomputable def moment (σ μ A : Measure (U n)) : E n :=
  ∫ u : U n, u.val ∂share σ μ A

private theorem int_val (A : Measure (U n)) [IsFiniteMeasure A] :
    Integrable (fun u : U n => u.val) A :=
  continuous_subtype_val.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

theorem moment_add [IsFiniteMeasure σ] [IsFiniteMeasure μ]
    (hμ : μ ≤ σ) (h : A + B = σ) (hb : (∫ u : U n, u.val ∂μ) = 0) :
    moment σ μ A + moment σ μ B = 0 := by
  have h₁ : A ≤ σ := h ▸ Measure.le_add_right le_rfl
  have h₂ : B ≤ σ := h ▸ Measure.le_add_left le_rfl
  unfold moment
  rw [← integral_add_measure ((int_val μ).mono_measure (share_le hμ h₁))
    ((int_val μ).mono_measure (share_le hμ h₂)), share_add hμ h, hb]

theorem moment_mem [IsFiniteMeasure σ] [IsFiniteMeasure μ]
    (hμ : μ ≤ σ) (ha : A ≤ σ) :
    moment σ μ A ∈ Submodule.span ℝ (Subtype.val '' μ.support) := by
  let S := Submodule.span ℝ (Subtype.val '' μ.support)
  have hm := share_le hμ ha
  change moment σ μ A ∈ S
  rw [← S.orthogonal_orthogonal, Submodule.mem_orthogonal]
  intro v hv
  have he : (fun u : U n => ⟪v,u.val⟫) =ᵐ[share σ μ A] fun _ => 0 := by
    filter_upwards [(Measure.absolutelyContinuous_of_le hm).ae_le
      (Measure.support_mem_ae (μ := μ))] with u hu
    exact (S.mem_orthogonal' v).mp hv _ (Submodule.subset_span (mem_image_of_mem _ hu))
  unfold moment
  rw [← integral_inner ((int_val μ).mono_measure hm), integral_congr_ae he, integral_zero]

variable {I : Type*} [TopologicalSpace I]

/-- On a family of measures bounded by a fixed finite measure, weak
continuity suffices for every integrable test of that measure. -/
theorem continuous_test [IsFiniteMeasure σ] (M : I → Measure (U n))
    (hle : ∀ i, M i ≤ σ)
    (hw : ∀ f : U n → ℝ, Continuous f → Continuous fun i => ∫ u, f u ∂M i)
    {f : U n → ℝ} (hf : Integrable f σ) : Continuous fun i => ∫ u, f u ∂M i := by
  apply continuous_iff_continuousAt.mpr
  intro i
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨g,hg,ig⟩ := hf.exists_boundedContinuous_integral_sub_le
    (by positivity : 0 < ε/3)
  have bound (k : I) : dist (∫ u, f u ∂M k) (∫ u, g u ∂M k) ≤ ε/3 := by
    rw [dist_eq_norm, ← integral_sub (hf.mono_measure (hle k)) (ig.mono_measure (hle k))]
    exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_measure (hle k) (Eventually.of_forall fun _ => norm_nonneg _)
        (hf.sub ig).norm).trans hg)
  filter_upwards [Metric.tendsto_nhds.mp ((hw g g.continuous).tendsto i) (ε/3)
    (by positivity)] with k hk
  refine (dist_triangle4 _ (∫ u, g u ∂M k) (∫ u, g u ∂M i) _).trans_lt ?_
  linarith only [bound k,hk, (dist_comm _ _).trans_le (bound i)]

theorem continuous_moment [IsFiniteMeasure σ] [IsFiniteMeasure μ]
    (M : I → Measure (U n)) (hle : ∀ i, M i ≤ σ)
    (hw : ∀ f : U n → ℝ, Continuous f → Continuous fun i => ∫ u, f u ∂M i) :
    Continuous fun i => moment σ μ (M i) := by
  let f (u : U n) := (μ.rnDeriv σ u).toReal • u.val
  have hi : Integrable f σ :=
    Integrable.smul_bdd Measure.integrable_toReal_rnDeriv 1 continuous_subtype_val.aestronglyMeasurable
      (Eventually.of_forall fun u => (mem_sphere_zero_iff_norm.mp u.property).le)
  have he (i : I) : moment σ μ (M i) = ∫ u, f u ∂M i :=
    integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ σ)
      ((Measure.rnDeriv_lt_top μ σ).filter_mono (Measure.absolutelyContinuous_of_le (hle i)).ae_le)
      (fun u => u.val)
  simp_rw [he]
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
    (continuous_pi_iff.mpr ?_ : Continuous fun i : I => (∫ u, f u ∂M i).ofLp)
  intro k
  let q := EuclideanSpace.proj k (𝕜 := ℝ)
  have hq (i : I) : (∫ u, f u ∂M i).ofLp k = ∫ u, q (f u) ∂M i :=
    (q.integral_comp_comm (hi.mono_measure (hle i))).symm
  simp_rw [hq]
  exact continuous_test M hle hw (q.integrable_comp hi)

end Dar.Cut
