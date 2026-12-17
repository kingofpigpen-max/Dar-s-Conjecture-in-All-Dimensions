module

public import Dar.GibbsAverageEnergy
public import Dar.GibbsCommon
public import Dar.ActionContinuity

@[expose] public section

/-!
# Weighted energy of the averaged representative

A continuous nonnegative weight changes the uniform estimate by
at most a fixed factor. The bound is independent of the smoothing
parameter and the original form.
-/

open Set Metric MeasureTheory Filter Module TauCeti ConvexBody
open scoped RealInnerProductSpace Pointwise

namespace Dar.Gibbs
open Competitor Boundary Boundary.Smoothing

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {s : ℝ} {q : U n → ℝ}

theorem bounded_action (hn : 2 ≤ n) (hi : (0:E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n)
    {v : U n → Blade n k} (hv : Measurable v) (hb : ∃ C : ℝ, ∀ u, ‖v u‖ ≤ C)
    {B : ℝ} (hp : ∀ u, 0 ≤ q u) (hq : ∀ u, q u ≤ B) :
    action K Y q univ v ≤ B * ∫ z, ⟪curvature Y k z.2 (v z.1),v z.1⟫ ∂joint K := by
  subst K
  obtain ⟨C,hC⟩ := hb
  obtain ⟨D,hD⟩ := curvature_bound n k hs
  let := surf_finite hn (K:=Y+s • unitBall n) ⟨0,hi⟩
  let : IsFiniteMeasure (joint (Y+s • unitBall n)) := by unfold joint; infer_instance
  have hc : Continuous (fun p : CurvatureOp n k × Blade n k => ⟪p.1 p.2,p.2⟫) :=
    (continuous_fst.clm_apply continuous_snd).inner continuous_snd
  have hm : Measurable (fun z : U n × E n => ⟪curvature Y k z.2 (v z.1),v z.1⟫) :=
    hc.measurable.comp (((measurable_curvature Y k).comp measurable_snd).prodMk
      (hv.comp measurable_fst))
  have hv' : Integrable (fun z => ⟪curvature Y k z.2 (v z.1),v z.1⟫)
      (joint (Y+s • unitBall n)) := by
    refine Integrable.of_bound (μ:=joint (Y+s • unitBall n)) hm.aestronglyMeasurable (|D| * |C| * |C|) ?_
    filter_upwards [joint_bundle hn ⟨0,hi⟩] with z hz
    have hu := (hC z.1).trans (le_abs_self _)
    have hL := ((curvature Y k z.2).le_opNorm_of_le hu).trans
      (mul_le_mul_of_nonneg_right ((hD Y z hz).trans (le_abs_self _)) (abs_nonneg _))
    exact (norm_inner_le_norm _ _).trans (mul_le_mul hL hu (norm_nonneg _) (by positivity))
  rw [action,preimage_univ,setIntegral_univ,← integral_const_mul]
  have h₀ := curvature_positive_ae_joint hn hs (Y:=Y) ⟨0,hi⟩ k
  apply integral_mono_of_nonneg _ (hv'.const_mul B)
  · filter_upwards [h₀] with z hz using mul_le_mul_of_nonneg_right (hq _) (hz.2 _)
  · filter_upwards [h₀] with z hz using mul_nonneg (hp _) (hz.2 _)

theorem weighted_energy (hn : 2 ≤ n) (hi : (0:E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) (k : ℕ) (hq : Continuous q)
    (hp : ∀ u, 0 ≤ q u) :
    ∃ C : ℝ, 0 < C ∧ ∀ {h : ℝ}, 0 < h → ∀ {α : E n → Form n k} {g : E n → ℝ},
      Controlled (potential K) α g →
      action K Y q univ (average (potential K) h α) ≤ C * ∫ y, g y := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨R,hR,hK⟩ := K.isCompact.isBounded.exists_pos_norm_le
  obtain ⟨C,hC,h⟩ := average_energy n k hn (lt_min hs hr) hR
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hq.continuousOn
  let H := gauge_potential hi hs he
  have hu (u) : q u ≤ |B|+1 :=
    ((Real.le_norm_self _).trans ((hB u (mem_univ _)).trans (le_abs_self _))).trans
      (le_add_of_nonneg_right zero_le_one)
  refine ⟨(|B|+1)*C,by positivity,?_⟩
  intro t ht α g ha
  rw [mul_assoc]
  refine (bounded_action hn hi hs he (H.average_measurable ht ha.measurable)
    (H.average_bound ht ha.bounded) hp hu).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact h (min_le_left _ _) he ((ball_subset_ball (min_le_right _ _)).trans hb)
    (fun x hx => mem_closedBall_zero_iff.mpr (hK x hx)) ht ha

end Dar.Gibbs
