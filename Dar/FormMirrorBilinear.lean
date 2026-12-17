module

public import Dar.FormMirrorLeading

@[expose] public section

/-!
# Uniform bounds for bilinear coefficients

It suffices to check continuity for pairs of fixed arguments.
This avoids differentiating a test field in order to estimate
a term of order zero.
-/

open Module Filter Set MeasureTheory
open scoped Topology

namespace Dar.Forms

noncomputable section

variable {E U V : Type*} [TopologicalSpace E] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
  {K : Set E} (L : E → U →ₗ[ℝ] V →ₗ[ℝ] ℝ)

theorem bilinear_continuous (hc : ∀ u v, ContinuousOn (fun z => L z u v) K) :
    ContinuousOn (fun z : E × U × V => L z.1 z.2.1 z.2.2) (K ×ˢ univ) := by
  let b := Module.finBasis ℝ U
  let d := Module.finBasis ℝ V
  let g (i : Fin (finrank ℝ U)) (j : Fin (finrank ℝ V)) (z : E × U × V) :=
    b.coord i z.2.1 * (d.coord j z.2.2 * L z.1 (b i) (d j))
  have he (z : E × U × V) : L z.1 z.2.1 z.2.2 = ∑ j, ∑ i, g i j z := by
    conv_lhs => rw [← b.sum_repr z.2.1,← d.sum_repr z.2.2]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      Finset.mul_sum,g,Basis.coord_apply]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  simp_rw [he]
  refine continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun i _ => ?_
  have h₁ : Continuous (fun z : E × U × V => b.coord i z.2.1) :=
    (b.coord i).toContinuousLinearMap.continuous.comp continuous_snd.fst
  have h₂ : Continuous (fun z : E × U × V => d.coord j z.2.2) :=
    (d.coord j).toContinuousLinearMap.continuous.comp continuous_snd.snd
  exact h₁.continuousOn.mul (h₂.continuousOn.mul
    ((hc (b i) (d j)).comp continuous_fst.continuousOn (fun _ h => h.1)))

theorem bilinear_bound (hK : IsCompact K)
    (hc : ∀ u v, ContinuousOn (fun z => L z u v) K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ u v, |L z u v| ≤ C * (‖u‖ * ‖v‖) := by
  let D := K ×ˢ (Metric.closedBall (0 : U) 1 ×ˢ Metric.closedBall (0 : V) 1)
  have hd : IsCompact D := hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨C,hC⟩ := hd.exists_bound_of_continuousOn
    ((bilinear_continuous L hc).mono (fun _ h => ⟨h.1,mem_univ _⟩))
  refine ⟨max C 0,le_max_right _ _,fun z hz u v => ?_⟩
  have hu : NormedSpace.normalize u ∈ Metric.closedBall (0 : U) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    by_cases h : u = 0
    · simp [h]
    exact (NormedSpace.norm_normalize h).le
  have hv : NormedSpace.normalize v ∈ Metric.closedBall (0 : V) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    by_cases h : v = 0
    · simp [h]
    exact (NormedSpace.norm_normalize h).le
  have h := (hC (z,NormedSpace.normalize u,NormedSpace.normalize v) ⟨hz,hu,hv⟩).trans (le_max_left _ 0)
  change ‖L z (NormedSpace.normalize u) (NormedSpace.normalize v)‖ ≤ _ at h
  rw [Real.norm_eq_abs] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (mul_nonneg (norm_nonneg u) (norm_nonneg v)))
  conv_lhs => rw [← NormedSpace.norm_smul_normalize u,← NormedSpace.norm_smul_normalize v]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,abs_mul,abs_norm]
  ring

end

end Dar.Forms
