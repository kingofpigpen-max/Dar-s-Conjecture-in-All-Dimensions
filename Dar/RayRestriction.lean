module

public import Dar.ShellPatch
public import Dar.RayL1
public import Dar.GibbsData

@[expose] public section

/-!
# Restriction to compact radial bands

On a fixed band the radial Gauss map agrees locally with a globally
Lipschitz map. Extending the restricted pullback by zero preserves its
pointwise energy bound and the integral estimate.
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Metric exteriorPower
open scoped ContDiff RealInnerProductSpace Pointwise NNReal Manifold Topology

namespace Dar.Boundary.Smoothing
open Competitor Vanishing Gibbs

noncomputable section

variable {n k : ℕ} [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]
    {K Y : ConvexBody (E n)} {r R a b h s : ℝ}
    {A : Opens (U n)} {J B D : Set (U n)}

omit [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)] in
theorem rayDomain_cone (hDA : D ⊆ A) :
    MapsTo (rayGauss K) (rayDomain K a b D) (radialCone A) := by
  intro y hy
  obtain ⟨u,hu,e⟩ := hy.2.2
  rw [← e]
  exact mem_radialCone (hDA hu)

omit [Fact (finrank ℝ (E n) = n-1+1)] in
theorem rayDomain_lift (hi : (0:E n) ∈ interior (K : Set (E n))) (hs : 0 < s)
    (he : K = Y+s • unitBall n) (ha : 0 < a)
    (hR : 0 < R) (ho : (K : Set (E n)) ⊆ closedBall 0 R) :
    ∃ (Γ : E n → E n) (L : ℝ≥0), LipschitzWith L Γ ∧
      ∀ y ∈ rayDomain K a b D, Γ =ᶠ[𝓝 y] rayGauss K := by
  obtain ⟨Γ,⟨L,hL⟩,hΓ⟩ := ray_lift hi (show 0 < (a/R)/2 by positivity)
    (rollingNormal_lipschitz Y s)
  refine ⟨Γ,L,hL,?_⟩
  intro y hy
  have hg : (a/R)/2 < gauge (K : Set (E n)) y := by
    apply lt_of_lt_of_le (half_lt_self (div_pos ha hR))
    exact (div_le_div_of_nonneg_right hy.1 hR.le).trans
      (le_gauge_of_subset_closedBall (absorbent_nhds_zero
        (mem_interior_iff_mem_nhds.mp hi)) hR.le ho)
  have hc := continuous_gauge K.convex (mem_interior_iff_mem_nhds.mp hi)
  filter_upwards [(hc.tendsto y).eventually (lt_mem_nhds hg)] with x hx
  have hx' : x ≠ 0 := by
    intro e
    have H : 0 < gauge (K : Set (E n)) x := lt_trans (by positivity) hx
    simp [e] at H
  rw [hΓ _ hx,rayGauss_eq hi hs he hx']
  subst K
  exact rollingNormal_on_frontier hs ⟨0,hi⟩ (radial_mem_frontier hi hx')

theorem rayForm_continuousOn (hi : (0:E n) ∈ interior (K : Set (E n))) (hs : 0 < s)
    (he : K = Y+s • unitBall n) (hc : K.IsC2Plus)
    (hd : Forms.Projective.Pole.SmoothAway K.innerSupportFun)
    (ha : 0<a) (hDA : D ⊆ A) (a₀ : A) (η : closedForms (𝓡 (n-1)) A k) :
    ContinuousOn (rayForm K a₀ η) (rayDomain K a b D) := by
  have comp : Continuous (fun p : Gibbs.Form n k × (E n →L[ℝ] E n) =>
      p.1.compContinuousLinearMap p.2) :=
    continuous_iff_continuousAt.mpr fun p =>
      (ContinuousAlternatingMap.hasStrictFDerivAt_compContinuousLinearMap p).continuousAt
  intro y hy
  have hy' : y ≠ 0 := norm_pos_iff.mp (ha.trans_le hy.1)
  have hs' := smooth_rayGauss hi hs he hc hd hy'
  have ht := (pull_smooth_cone a₀ η (rayDomain_cone hDA hy)).continuousAt.comp hs'.continuousAt
  exact (comp.continuousAt.comp
    (ht.prodMk_nhds (hs'.continuousAt_fderiv (by simp)))).continuousWithinAt


theorem ray_restriction (n k : ℕ) [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hk' : k ≤ n-3) {r R a b M : ℝ}
    (hr : 0 < r) (hR : 0 < R) (ha : 0 < a) (hb : a < b) (hM : 0 < M) :
    ∃ C G : ℝ, 0 < C ∧ 0 < G ∧
    ∀ {K Y : ConvexBody (E n)} {s : ℝ}, r ≤ s →
      K = Y+s • unitBall n → ball (0:E n) r ⊆ (K : Set (E n)) →
      (K : Set (E n)) ⊆ closedBall 0 R → K.IsC2Plus → Forms.Projective.Pole.SmoothAway K.innerSupportFun →
      ∀ {A : Opens (U n)} {D : Set (U n)}, IsCompact D → D ⊆ A →
      IsCompact (rayDomain K a b D) →
      ∀ (a₀ : A) (η : closedForms (𝓡 (n-1)) A k),
        action K Y (fun _ => 1) D (normalVector η) ≤ M →
        ∃ (α : E n → Gibbs.Form n k) (g : E n → ℝ),
          Controlled (potential K) α g ∧ (∫ y, g y) ≤ G ∧
          ContinuousOn α (rayDomain K a b D) ∧
          (∫ y in rayDomain K a b D, ‖α y‖) ≤ C ∧
          EqOn α (rayForm K a₀ η) (rayDomain K a b D) := by
  obtain ⟨U,hU,hE⟩ := ray_integral n k hn hk hk' hr hR ha hb
  obtain ⟨V,hV,hL⟩ := ray_l1 n k hn hk hk' hr hR ha hb
  refine ⟨V*(1+U*M),U*M,by positivity,by positivity,?_⟩
  intro K Y s hs he hi ho hc hd A D hD hDA hW a₀ η hη
  obtain ⟨g,hm,hg,hg',hG,hp⟩ := hE hs he hi ho hc hd hD hDA a₀ η
  have hu := hG.trans (mul_le_mul_of_nonneg_left hη hU.le)
  have hv := (hL hs he hi ho hc hd hD hDA a₀ η g hm hg hg' hp).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right hu 1) hV.le)
  let W := rayDomain K a b D
  let α := W.indicator (rayForm K a₀ η)
  have e : EqOn α (rayForm K a₀ η) W := fun _ hx => indicator_of_mem hx _
  have hf := rayForm_continuousOn (b:=b)
    (mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds _ hr) hi))
    (hr.trans_le hs) he hc hd ha hDA a₀ η
  have hα : Measurable α := (Over.indicator_measurable hW.measurableSet
    (continuousOn_iff_continuous_domRestrict.mp hf).stronglyMeasurable).measurable
  refine ⟨α,g,⟨hα,?_,hm,hg,hg',?_⟩,hu,hf.congr e,?_,e⟩
  · obtain ⟨B,hB⟩ := hW.exists_bound_of_continuousOn hf
    refine ⟨max B 0,fun y => ?_⟩
    by_cases hy : y ∈ W
    · rw [e hy]
      exact (hB y hy).trans (le_max_left _ _)
    rw [show α y = 0 from indicator_of_notMem hy _,norm_zero]
    exact le_max_right _ _
  · filter_upwards [hp] with y hy
    intro w
    by_cases hw : y ∈ W
    · rw [e hw]
      exact hy hw w
    rw [show α y = 0 from indicator_of_notMem hw _]
    simpa using mul_nonneg (hg y)
      (sq_nonneg ‖ιMulti ℝ k (root (fderiv ℝ (gradient (potential K)) y) ∘ w)‖)
  · exact (setIntegral_congr_fun hW.measurableSet
      (fun y hy => congrArg norm (e hy))).trans_le hv

end
end Dar.Boundary.Smoothing
