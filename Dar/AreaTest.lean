module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

/-!
# Tests for surface area measures

The projection kernel is a continuous test. To read off an atom at a
single direction, use continuous functions between zero and one on
successively smaller caps. The sequence depends only on the direction,
so it can be used for every measure in a comparison.
-/

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Dar

local notation "S" n:max => (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- Continuous nonnegative tests and the indicators of singleton directions. -/
inductive Test {n : ℕ} : (S n → ℝ) → Prop where
  | continuous {f : S n → ℝ} (hc : Continuous f) (hn : ∀ u, 0 ≤ f u) : Test f
  | singleton (v : S n) : Test (({v} : Set (S n)).indicator (fun _ => (1 : ℝ)))

namespace Test

variable {n : ℕ} {f : S n → ℝ}

/-- The absolute cosine kernel in Cauchy's projection formula. -/
theorem projection (x : EuclideanSpace ℝ (Fin n)) :
    Test (fun u : S n => |⟪x, u.val⟫|) :=
  .continuous (continuous_const.inner continuous_subtype_val).abs (fun _ => abs_nonneg _)

theorem nonneg (hf : Test f) : ∀ u, 0 ≤ f u := by
  cases hf with
  | continuous _ hn => exact hn
  | singleton v =>
    intro u
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem integrable (hf : Test f) (μ : Measure (S n)) [IsFiniteMeasure μ] :
    Integrable f μ := by
  cases hf with
  | continuous hc _ =>
    exact hc.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  | singleton v =>
    exact (integrable_const (1 : ℝ)).indicator (measurableSet_singleton v)

private noncomputable def cap (v : S n) (i : ℕ) (u : S n) : ℝ :=
  max 0 (1 - (i : ℝ) * dist u v)

private theorem continuous_cap (v : S n) (i : ℕ) : Continuous (cap v i) :=
  continuous_const.max (continuous_const.sub
    (continuous_const.mul (continuous_id.dist continuous_const)))

private theorem bound_cap (v : S n) (i : ℕ) (u : S n) : ‖cap v i u‖ ≤ 1 := by
  rw [Real.norm_eq_abs, cap, abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) dist_nonneg))

private theorem tendsto_cap (v u : S n) :
    Tendsto (fun i => cap v i u) atTop
      (𝓝 (({v} : Set (S n)).indicator (fun _ => (1 : ℝ)) u)) := by
  by_cases h : u = v
  · subst u
    simp [cap]
  rw [Set.indicator_of_notMem (show u ∉ ({v} : Set (S n)) from h)]
  have hd := dist_pos.mpr h
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / dist u v)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with i hi
  have hi' : 1 ≤ (i : ℝ) * dist u v :=
    (div_le_iff₀ hd).mp (hN.le.trans (Nat.cast_le.mpr hi))
  exact (max_eq_left (sub_nonpos.mpr hi')).symm

/-- A single sequence gives convergence against all finite measures,
including measures charging the specified direction. -/
theorem approx (hf : Test f) :
    ∃ g : ℕ → S n → ℝ, (∀ i, Continuous (g i)) ∧
      ∀ (μ : Measure (S n)) [IsFiniteMeasure μ],
        Tendsto (fun i => ∫ u, g i u ∂μ) atTop (𝓝 (∫ u, f u ∂μ)) := by
  cases hf with
  | continuous hc _ => exact ⟨fun _ => f, fun _ => hc, fun _ _ => tendsto_const_nhds⟩
  | singleton v =>
    refine ⟨cap v, continuous_cap v, fun μ _ => ?_⟩
    exact tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun i => (continuous_cap v i).aestronglyMeasurable) (integrable_const _)
      (fun i => Eventually.of_forall (bound_cap v i))
      (Eventually.of_forall (tendsto_cap v))

end Test

end Dar
