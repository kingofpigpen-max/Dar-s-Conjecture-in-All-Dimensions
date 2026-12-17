module

public import Dar.GibbsSlice
public import Dar.GibbsRange
public import Dar.RayAction

@[expose] public section

/-!
# Bounded tests on the gradient annulus
-/

open Set MeasureTheory Filter Module TauCeti exteriorPower ConvexBody Metric
open scoped RealInnerProductSpace Pointwise

namespace Dar.Gibbs
open Competitor Boundary Boundary.Smoothing

noncomputable section

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {s : ℝ}
    {ξ : U n → Blade n k} {B : E n → Blade n k}

variable (hi : (0:E n) ∈ interior (K : Set (E n))) (hs : 0 < s)
  (he : K = Y+s • unitBall n)

include hi hs he

theorem compact_annulus : IsCompact (annulus K 1 2) := by
  have H := gauge_potential hi hs he
  have hc : IsCompact {y : E n | ‖y‖ ∈ Icc (1:ℝ) 2} :=
    (isCompact_closedBall (0:E n) 2).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm) (fun _ hy => mem_closedBall_zero_iff.mpr hy.2)
  exact H.compact_preimage (by simp [potential]) hc

theorem annulus_ne_zero {y : E n} (hy : y ∈ annulus K 1 2) : y ≠ 0 := by
  intro h
  have h₀ : 1 ≤ ‖gradient (potential K) y‖ := hy.1
  rw [h,gradient_potential hi hs he,coneLift,gauge_zero,zero_smul,norm_zero] at h₀
  exact not_le_of_gt one_pos h₀

theorem shellTest_continuous (hξ : Continuous ξ) :
    ContinuousOn (shellTest K ξ) (annulus K 1 2) := by
  let J := annulus K 1 2
  let u := fun y => normal K (Boundary.radial K y)
  have hu : ContinuousOn u J := by
    rw [continuousOn_iff_continuous_domRestrict,Topology.IsInducing.subtypeVal.continuous_iff]
    have hc : ContinuousOn (fun y => gauss Y (Boundary.radial K y)) J := by
      apply ContinuousOn.congr (show ContinuousOn (rollingNormal Y s ∘ Boundary.radial K) J from
        (rollingNormal_lipschitz Y s).continuous.comp_continuousOn
          (fun _ hy => (radial_continuousAt hi (annulus_ne_zero hi hs he hy)).continuousWithinAt))
      intro y hy
      have hf := radial_mem_frontier hi (annulus_ne_zero hi hs he hy)
      change gauss Y (Boundary.radial K y) = rollingNormal Y s (Boundary.radial K y)
      rw [frontier_gauss hi hs he hf]
      subst K
      exact (rollingNormal_on_frontier hs ⟨0,hi⟩ hf).symm
    exact continuousOn_iff_continuous_domRestrict.mp (hc.congr (fun _ hy =>
      (frontier_gauss hi hs he (radial_mem_frontier hi (annulus_ne_zero hi hs he hy))).symm))
  have ht : Continuous (Competitor.h K) := Convex.continuous_innerSupportFun_sphere K
  have hp (y) (hy : y ∈ J) : Competitor.h K (u y) ≠ 0 := by
    have hf := radial_mem_frontier hi (annulus_ne_zero hi hs he hy)
    have hh := (mem_bundle_iff.mpr (normal_spec ⟨0,hi⟩ hf)).2
    exact hh.symm.trans_ne ((real_inner_comm _ _).trans_ne (normal_inner_pos hi hf).ne')
  have hr := (continuous_gauge K.convex (mem_interior_iff_mem_nhds.mp hi)).continuousOn
    (s:=J)
  have hr₀ (y) (hy : y ∈ J) : gauge (K : Set (E n)) y ^ n ≠ 0 :=
    pow_ne_zero _ (radial_gauge_pos hi (annulus_ne_zero hi hs he hy)).ne'
  have hv := (continuous_exteriorPower (V := E n) k).comp_continuousOn
    ((angular_continuous n).comp_continuousOn hu)
  exact (((hr.pow k).div (hr.pow n) hr₀).div (ht.comp_continuousOn hu) hp).smul
    ((prepend n k).continuous.continuousOn.clm_apply
      (hv.clm_apply (hξ.comp_continuousOn hu)))

theorem shellPair_integrable (hξ : Continuous ξ) (hm : Measurable B)
    (hb : ∃ C : ℝ, ∀ y ∈ annulus K 1 2, ‖B y‖ ≤ C) :
    IntegrableOn (shellPair K ξ B) (annulus K 1 2) := by
  let D := fun y => fderiv ℝ (fun y => ‖gradient (potential K) y‖) y
  let J := annulus K 1 2
  have hj := compact_annulus hi hs he
  have hd : Measurable D := measurable_fderiv ℝ _
  have hi' : Measurable (fun y => insertOne (D y) (B y)) :=
    insertOne_continuous.measurable.comp (hd.prodMk hm)
  have hc := shellTest_continuous hi hs he hξ
  have hm' : AEStronglyMeasurable (shellPair K ξ B) (volume.restrict J) :=
    hi'.aestronglyMeasurable.inner (hc.aestronglyMeasurable hj.measurableSet)
  obtain ⟨C,hC⟩ := hb
  obtain ⟨R,hR⟩ := hj.exists_bound_of_continuousOn hc
  obtain ⟨L,hL⟩ := potential_lipschitz hi hs he
  have hn : LipschitzWith L (fun y => ‖gradient (potential K) y‖) := by
    have hn := lipschitzWith_one_norm.comp hL
    rw [one_mul] at hn
    exact hn
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (0:E n →L[ℝ] ℝ) L).prod
    (isCompact_closedBall (0:Blade n k) C)).exists_bound_of_continuousOn
    insertOne_continuous.continuousOn
  refine (integrableOn_const hj.measure_lt_top.ne (C:=M*R)).mono' hm' ?_
  filter_upwards [ae_restrict_mem hj.measurableSet] with y hy
  have hv : ‖insertOne (D y) (B y)‖ ≤ M := hM (D y,B y)
    ⟨mem_closedBall_zero_iff.mpr (norm_fderiv_le_of_lipschitz ℝ hn),
      mem_closedBall_zero_iff.mpr (hC y hy)⟩
  exact (norm_inner_le_norm (𝕜:=ℝ) _ _).trans (mul_le_mul hv (hR y hy) (norm_nonneg _)
    ((norm_nonneg _).trans hv))

end
end Dar.Gibbs
