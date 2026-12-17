module

public import Dar.ParallelSurface
public import Dar.RollingLocal
public import Dar.RollingPatch

@[expose] public section

/-!
# Curvature of a parallel surface on a contact patch

On the patch in the interior of K, the parallel surfaces of the
intersection C and of L have the same Gauss map locally. Transport
their common curvature integral back to the original surface of L.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal
namespace Dar.Boundary
open Competitor

variable {n k : ℕ} {K L C Y : ConvexBody (E n)} {s t : ℝ}

theorem measurable_curvature_test (Y : ConvexBody (E n)) (v : Blade n k) :
    Measurable (fun x => ⟪curvature Y k x v,v⟫) := by
  have h : Continuous (fun A : CurvatureOp n k => ⟪A v,v⟫) := by fun_prop
  exact h.measurable.comp (measurable_curvature Y k)

theorem curvature_test_bound (Y : ConvexBody (E n)) (ht : 0 < t) (v : Blade n k) :
    ∃ b : ℝ, ∀ z ∈ bundle (Y+t • unitBall n), ‖⟪curvature Y k z.2 v,v⟫‖ ≤ b := by
  obtain ⟨b,hb⟩ := curvature_bound n k ht
  refine ⟨b*‖v‖*‖v‖,fun z hz => ?_⟩
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((curvature Y k z.2).le_of_opNorm_le (hb Y _ hz) v) (norm_nonneg _))

variable [NeZero n]

theorem curvature_patch_change (hn : 2 ≤ n) (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (hC : (0 : E n) ∈ interior (C : Set (E n)))
    (hs : 0 < s) (he : L = Y+s • unitBall n)
    (ht : 0 < t) (f : U n → ℝ) (hf : Measurable f) (hb : ∃ b : ℝ, ∀ u, ‖f u‖ ≤ b)
    (v : Blade n k) :
    (∫ z in Prod.fst ⁻¹' sectorL K L C, f z.1 * ⟪curvature C k z.2 v,v⟫ ∂joint (C+t • unitBall n)) =
      ∫ z in Prod.snd ⁻¹' interior (K : Set (E n)),
        |(ContinuousLinearMap.id ℝ (E n) + t • shape Y z.2).det| *
          (f z.1 * ⟪curvature Y k (z.2+t • z.1.val) v,v⟫) ∂joint L := by
  have hL : (0 : E n) ∈ interior (L : Set (E n)) :=
    interior_mono (hi.subset.trans inter_subset_right) hC
  have hm := joint_bundle hn ((show (interior (L : Set (E n))).Nonempty from ⟨0,hL⟩).mono
    (interior_mono (parallel_subset L t)))
  rw [joint_parallel_sector hn hi ⟨0,hC⟩ ⟨s,Y,hs,he⟩ ht.le]
  let G := fun z : U n × E n => f z.1 * ⟪curvature L k z.2 v,v⟫
  refine Eq.trans (b := ∫ z in patch K t, G z ∂joint (L+t • unitBall n)) (integral_congr_ae ?_) ?_
  · filter_upwards [ae_mono Measure.restrict_le_self hm,
      ae_restrict_mem (measurable_patch K t)] with z hz hp
    have heq := shape_patch hi ht.le (x := z.2) (u := z.1) hz hp
    simp only [G,curvature,heq]
  let g := (patch K t).indicator G
  have hgm : Measurable g := ((hf.comp measurable_fst).mul
    ((measurable_curvature_test L v).comp measurable_snd)).indicator (measurable_patch K t)
  have hgb : ∃ b : ℝ, ∀ z ∈ bundle (L+t • unitBall n), ‖g z‖ ≤ b := by
    obtain ⟨a,ha⟩ := hb
    obtain ⟨b,hb⟩ := curvature_test_bound L ht v
    refine ⟨‖a‖ * ‖b‖,fun z hz => ?_⟩
    by_cases hp : z ∈ patch K t
    · rw [show g z = G z from indicator_of_mem hp _]
      unfold G
      rw [norm_mul]
      exact mul_le_mul ((ha _).trans (Real.le_norm_self _)) ((hb _ hz).trans (Real.le_norm_self _))
        (norm_nonneg _) (norm_nonneg _)
    · rw [show g z = 0 from indicator_of_notMem hp _,norm_zero]; positivity
  rw [←integral_indicator (measurable_patch K t),
    ←integral_indicator (measurable_snd isOpen_interior.measurableSet)]
  refine (joint_parallel_change hn hL hs he ht.le g hgm hgb).trans (integral_congr_ae ?_)
  filter_upwards [joint_bundle hn ⟨0,hL⟩] with z hz
  have hp : (z.1,z.2+t • z.1.val) ∈ patch K t ↔ z.2 ∈ interior (K : Set (E n)) := by
    change z.2+t • z.1.val-t • z.1.val ∈ interior (K : Set (E n)) ↔ _
    rw [add_sub_cancel_right]
  have heq : shape L (z.2+t • z.1.val) = shape Y (z.2+t • z.1.val) := by
    have h0 : 0 < coreDist L (z.2+t • z.1.val) := by
      rw [coreDist_ray (x := z.2) (u := z.1) hz ht.le]; exact ht
    rw [he] at h0 ⊢
    exact shape_parallel hs.le h0
  by_cases hm : z.2 ∈ interior (K : Set (E n))
  · rw [indicator_of_mem (show z ∈ Prod.snd ⁻¹' interior (K : Set (E n)) from hm)]
    simp only [g,indicator_of_mem (hp.mpr hm),G,curvature,heq]
  · rw [indicator_of_notMem (show z ∉ Prod.snd ⁻¹' interior (K : Set (E n)) from hm)]
    simp only [g,indicator_of_notMem (mt hp.mp hm),mul_zero]

end Dar.Boundary
