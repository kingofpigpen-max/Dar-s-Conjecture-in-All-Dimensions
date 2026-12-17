module

public import Dar.GibbsAverageEnergy
public import Dar.WeightedField

@[expose] public section

/-!
# Weighted energy of averaged normal fields
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Metric exteriorPower
open scoped ContDiff RealInnerProductSpace Pointwise NNReal Manifold Topology

namespace Dar.Boundary.Smoothing
open Competitor Vanishing Gibbs

noncomputable section

variable {n k : ℕ} [NeZero n]
    {K Y : ConvexBody (E n)} {r R a b h s : ℝ}
    {A : Opens (U n)} {J B D : Set (U n)}

private theorem weighted_bound (hn : 2 ≤ n)
    (hi : (0:E n) ∈ interior (K : Set (E n))) (hs : 0<s) (he : K=Y+s • unitBall n)
    {q : U n → ℝ} {Q : ℝ} (hq : ∀ u, 0 ≤ q u) (hQ : ∀ u, q u ≤ Q)
    {v : U n → Blade n k} (hm : Measurable v) (hb : ∃ D, ∀ u, ‖v u‖ ≤ D) :
    action K Y q univ v ≤ Q * ∫ z, ⟪curvature Y k z.2 (v z.1),v z.1⟫ ∂joint K := by
  subst K
  have hc : Continuous (fun p : CurvatureOp n k × Blade n k => ⟪p.1 p.2,p.2⟫) :=
    (continuous_fst.clm_apply continuous_snd).inner continuous_snd
  have hi0 : (interior (↑(Y+s • unitBall n) : Set (E n))).Nonempty := ⟨0,hi⟩
  let := surf_finite hn hi0
  let : IsFiniteMeasure (joint (Y+s • unitBall n)) := by unfold joint; infer_instance
  obtain ⟨M,hM⟩ := curvature_bound n k hs
  obtain ⟨D,hD⟩ := hb
  have ht : Integrable (fun z => ⟪curvature Y k z.2 (v z.1),v z.1⟫)
      (joint (Y+s • unitBall n)) := by
    refine (integrable_const (M*D*D)).mono' (hc.measurable.comp
      (((measurable_curvature Y k).comp measurable_snd).prodMk
        (hm.comp measurable_fst))).aestronglyMeasurable ?_
    filter_upwards [joint_bundle hn hi0] with z hz
    let W := curvature Y k z.2
    have hd := (norm_nonneg _).trans (hD z.1)
    have hw : ‖W‖ ≤ M := hM Y z hz
    have hl := (W.le_opNorm (v z.1)).trans
      (mul_le_mul hw (hD z.1) (norm_nonneg _) ((norm_nonneg W).trans hw))
    exact (norm_inner_le_norm (W (v z.1)) (v z.1)).trans
      (mul_le_mul hl (hD z.1) (norm_nonneg _) (mul_nonneg ((norm_nonneg W).trans hw) hd))
  have hp := curvature_positive_ae_joint hn hs ⟨0,hi⟩ k
  rw [action,preimage_univ,setIntegral_univ,← integral_const_mul]
  exact integral_mono_of_nonneg
    (hp.mono fun z hz => mul_nonneg (hq z.1) (hz.inner_nonneg_left _))
    (ht.const_mul Q)
    (hp.mono fun z hz => mul_le_mul_of_nonneg_right (hQ z.1) (hz.inner_nonneg_left _))

theorem Weight.average_action {q : U n → ℝ} (w : Weight A J q) (hn : 2 ≤ n)
    (k : ℕ) (hr : 0<r) (hR : 0<R) (G : ℝ) :
    ∃ C : ℝ, ∀ {K Y : ConvexBody (E n)} {s : ℝ}, r ≤ s →
      K = Y+s • unitBall n → ball (0:E n) r ⊆ (K:Set (E n)) →
      (K:Set (E n)) ⊆ closedBall 0 R → ∀ {h : ℝ}, 0 < h →
      ∀ {α : E n → Gibbs.Form n k} {g : E n → ℝ}, Controlled (potential K) α g →
      (∫ y, g y) ≤ G → action K Y q univ (average (potential K) h α) ≤ C := by
  obtain ⟨B,hB,h⟩ := average_energy n k hn hr hR
  obtain ⟨Q,hQ⟩ := isCompact_univ.exists_bound_of_continuousOn w.continuous.continuousOn
  refine ⟨|Q| * (B*G),?_⟩
  intro K Y s hs he hb ho t ht α g hα hg
  have hi : (0:E n) ∈ interior (K : Set (E n)) :=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds _ hr) hb)
  have H := gauge_potential hi (hr.trans_le hs) he
  apply le_trans (weighted_bound hn hi (hr.trans_le hs) he w.nonneg
    (fun u => (le_abs_self _).trans ((hQ u (mem_univ u)).trans (le_abs_self Q)))
    (H.average_measurable ht hα.measurable) (H.average_bound ht hα.bounded))
  exact mul_le_mul_of_nonneg_left
    ((h hs he hb ho ht hα).trans (mul_le_mul_of_nonneg_left hg hB.le)) (abs_nonneg _)

end
end Dar.Boundary.Smoothing
