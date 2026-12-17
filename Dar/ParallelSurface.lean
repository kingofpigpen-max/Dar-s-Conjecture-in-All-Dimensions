module

public import Dar.SummandChange

@[expose] public section

/-!
# The joint measure of a parallel surface

An offset preserves the normal coordinate of a supporting pair. The
Jacobian in the position coordinate is the determinant of I + t W.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal
namespace Dar.Boundary
open Competitor

variable {n : ℕ} {K Y : ConvexBody (E n)} {s t : ℝ}

theorem unitBall_bundle (u : U n) : (u,u.val) ∈ bundle (unitBall n) := by
  have hn := mem_sphere_zero_iff_norm.mp u.property
  constructor
  · change u.val ∈ (↑(unitBall n) : Set (E n))
    rw [coe_unitBall,Metric.mem_closedBall,dist_zero_right,hn]
  · change ⟪u.val,u.val⟫ = (unitBall n).innerSupportFun u.val
    rw [innerSupportFun_unitBall,real_inner_self_eq_norm_sq,hn,one_pow]

theorem unitBall_bundle_unique (u : U n) (y : E n) (hy : (u,y) ∈ bundle (unitBall n)) :
    y = u.val := by
  have hn := mem_sphere_zero_iff_norm.mp u.property
  have hm : y ∈ (↑(unitBall n) : Set (E n)) := hy.1
  rw [coe_unitBall,Metric.mem_closedBall,dist_zero_right] at hm
  have he : ⟪y,u.val⟫ = (unitBall n).innerSupportFun u.val := hy.2
  rw [innerSupportFun_unitBall,hn] at he
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  rw [norm_sub_sq_real,he,hn]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hm 2]

variable [NeZero n]

theorem parallel_surf_change (hn : 2 ≤ n) (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) (ht : 0 ≤ t) (f : E n → ℝ)
    (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x ∈ frontier (↑(K+t • unitBall n) : Set (E n)), ‖f x‖ ≤ C) :
    (∫ x, f x ∂surf (K+t • unitBall n)) =
      ∫ x, |(ContinuousLinearMap.id ℝ (E n) + t • shape Y x).det| *
        f (x+t • (normal K x).val) ∂surf K := by
  have h₀ : (0 : E n) ∈ unitBall n := interior_subset (zero_mem_interior_unitBall n)
  have h := summand_change hn hi hs he (P := id) (R := fun _ => ContinuousLinearMap.id ℝ (E n))
    h₀ unitBall_bundle unitBall_bundle_unique LipschitzWith.id.lipschitzOnWith
    (fun _ => hasFDerivAt_id _) (fun _ => continuousAt_const) (fun _ _ h => h) ht f hf hb
  simpa only [ContinuousLinearMap.id_comp,id_eq] using h

theorem joint_parallel_change (hn : 2 ≤ n) (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) (ht : 0 ≤ t) (f : U n × E n → ℝ)
    (hf : Measurable f) (hb : ∃ C : ℝ, ∀ z ∈ bundle (K+t • unitBall n), ‖f z‖ ≤ C) :
    (∫ z, f z ∂joint (K+t • unitBall n)) =
      ∫ z, |(ContinuousLinearMap.id ℝ (E n) + t • shape Y z.2).det| *
        f (z.1,z.2+t • z.1.val) ∂joint K := by
  have hj : (0 : E n) ∈ interior (↑(K+t • unitBall n) : Set (E n)) :=
    interior_mono (parallel_subset K t) hi
  have he' := parallel_add_summand he (unitBall n) t
  let g := fun x => f (gaussDirection (Y+t • unitBall n) x,x)
  have hgm : Measurable g := hf.comp ((measurable_gaussDirection _).prodMk measurable_id)
  have hgb : ∃ C : ℝ, ∀ x ∈ frontier (↑(K+t • unitBall n) : Set (E n)), ‖g x‖ ≤ C := by
    obtain ⟨C,hC⟩ := hb
    refine ⟨C,fun x hx => ?_⟩
    unfold g
    rw [gaussDirection_on_frontier ⟨0,hj⟩ hs he' hx]
    exact hC _ (mem_bundle_iff.mpr (normal_spec ⟨0,hj⟩ hx))
  have hRm : Measurable (fun z : U n × E n =>
      |(ContinuousLinearMap.id ℝ (E n) + t • shape Y z.2).det| *
        f (z.1,z.2+t • z.1.val)) := by
    have hM : Measurable (fun z : U n × E n =>
        ContinuousLinearMap.id ℝ (E n) + t • shape Y z.2) :=
      measurable_const.add ((show Measurable (fun _ : U n × E n => t) from measurable_const).smul
        ((measurable_shape Y).comp measurable_snd))
    exact (ContinuousLinearMap.continuous_det.measurable.comp hM).norm.mul
      (hf.comp (show Continuous (fun z : U n × E n => (z.1,z.2+t • z.1.val))
        by fun_prop).measurable)
  rw [joint,joint,integral_map (ae_pair hn ⟨0,hj⟩) hf.aestronglyMeasurable,
    integral_map (ae_pair hn ⟨0,hi⟩) hRm.aestronglyMeasurable]
  refine Eq.trans (b := ∫ x, g x ∂surf (K+t • unitBall n)) (integral_congr_ae ?_) ?_
  · filter_upwards [ae_frontier _] with x hx
    simp only [g,gaussDirection_on_frontier ⟨0,hj⟩ hs he' hx]
  refine (parallel_surf_change hn hi hs he ht g hgm hgb).trans (integral_congr_ae ?_)
  filter_upwards [ae_frontier K] with x hx
  have hp := parallel_bundle ht (mem_bundle_iff.mpr (normal_spec ⟨0,hi⟩ hx))
  have hfx := (mem_bundle_iff.mp hp).mem_frontier
  have heq := (gaussDirection_on_frontier ⟨0,hj⟩ hs he' hfx).trans
    (normal_eq_of_bundle ⟨0,hj⟩ ⟨s,_,hs,he'⟩ hp)
  simp only [g,heq]

end Dar.Boundary
