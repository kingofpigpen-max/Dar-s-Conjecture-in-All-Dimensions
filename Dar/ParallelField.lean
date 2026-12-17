module

public import Dar.ParallelPatch

@[expose] public section

/-!
# Change of variables for a field of exterior vectors

The normal is constant on each parallel ray. A continuous field on
the normal sphere can therefore be kept fixed under the change of
variables, as can a bounded measurable scalar multiplier.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal
namespace Dar.Boundary
open Competitor

variable {n k : ℕ} [NeZero n] {K L C Y : ConvexBody (E n)} {s t : ℝ}

set_option maxHeartbeats 800000 in
theorem field_patch_change (hn : 2 ≤ n) (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (hC : (0 : E n) ∈ interior (C : Set (E n)))
    (hs : 0 < s) (he : L = Y+s • unitBall n)
    (ht : 0 < t) (f : U n → ℝ) (hf : Measurable f) (hb : ∃ b : ℝ, ∀ u, ‖f u‖ ≤ b)
    (v : U n → Blade n k) (hv : Continuous v) :
    (∫ z in Prod.fst ⁻¹' sectorL K L C, f z.1 * ⟪curvature C k z.2 (v z.1),v z.1⟫ ∂joint (C+t • unitBall n)) =
      ∫ z in Prod.snd ⁻¹' interior (K : Set (E n)),
        |(ContinuousLinearMap.id ℝ (E n) + t • shape Y z.2).det| *
          (f z.1 * ⟪curvature Y k (z.2+t • z.1.val) (v z.1),v z.1⟫) ∂joint L := by
  have hL : (0 : E n) ∈ interior (L : Set (E n)) :=
    interior_mono (hi.subset.trans inter_subset_right) hC
  have hm := joint_bundle hn ((show (interior (L : Set (E n))).Nonempty from ⟨0,hL⟩).mono
    (interior_mono (parallel_subset L t)))
  rw [joint_parallel_sector hn hi ⟨0,hC⟩ ⟨s,Y,hs,he⟩ ht.le]
  let G := fun z : U n × E n => f z.1 * ⟪curvature L k z.2 (v z.1),v z.1⟫
  refine Eq.trans (b := ∫ z in patch K t, G z ∂joint (L+t • unitBall n)) (integral_congr_ae ?_) ?_
  · filter_upwards [ae_mono Measure.restrict_le_self hm,
      ae_restrict_mem (measurable_patch K t)] with z hz hp
    have heq := shape_patch hi ht.le (x := z.2) (u := z.1) hz hp
    simp only [G,curvature,heq]
  let g := (patch K t).indicator G
  have hcont : Continuous (fun p : U n × CurvatureOp n k => ⟪p.2 (v p.1),v p.1⟫) :=
    (continuous_snd.clm_apply (hv.comp continuous_fst)).inner (hv.comp continuous_fst)
  have hgm : Measurable g := ((hf.comp measurable_fst).mul
    (hcont.measurable.comp (measurable_fst.prodMk ((measurable_curvature L k).comp
      measurable_snd)))).indicator (measurable_patch K t)
  have hgb : ∃ b : ℝ, ∀ z ∈ bundle (L+t • unitBall n), ‖g z‖ ≤ b := by
    obtain ⟨a,ha⟩ := hb
    obtain ⟨d,hd⟩ := curvature_bound n k ht
    obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
    refine ⟨‖a‖ * (|d| * |b| * |b|),fun z hz => ?_⟩
    by_cases hp : z ∈ patch K t
    · rw [show g z = G z from indicator_of_mem hp _]
      unfold G
      rw [norm_mul]
      apply mul_le_mul ((ha _).trans (Real.le_norm_self _)) _ (norm_nonneg _) (norm_nonneg _)
      have hw := (hb z.1 (mem_univ _)).trans (le_abs_self _)
      exact (norm_inner_le_norm _ _).trans (mul_le_mul
        ((curvature L k z.2).le_of_opNorm_le ((hd L z hz).trans (le_abs_self _)) _ |>.trans
          (mul_le_mul_of_nonneg_left hw (abs_nonneg _))) hw (norm_nonneg _) (by positivity))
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
