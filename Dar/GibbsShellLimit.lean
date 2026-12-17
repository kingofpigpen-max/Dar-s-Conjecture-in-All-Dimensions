module

public import Dar.GibbsPairLimit

@[expose] public section

/-!
# Weak convergence on the shell of the gauge
-/

open Set MeasureTheory Filter Module TauCeti exteriorPower ConvexBody Topology TopologicalSpace
open scoped RealInnerProductSpace Pointwise Manifold

namespace Dar.Gibbs
open Competitor Boundary Boundary.Smoothing Vanishing

noncomputable section

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {s : ℝ}
  {A D : Opens (U n)} {J : Set (U n)} {v : E n → E n}
  {α : E n → Form n k} {g : E n → ℝ} {ξ : U n → Blade n k}
  (N : Neighborhood K v A D J) (hi : (0:E n) ∈ interior (K : Set (E n)))
  (hs : 0 < s) (he : K = Y+s • unitBall n)
  (hξ : Continuous ξ) (hξ₀ : EqOn ξ 0 Jᶜ)

include N hi hs he

theorem shell_inside {y : E n} (hy : y ∈ annulus K 1 2)
    (hu : normal K (Boundary.radial K y) ∈ J) : y ∈ N.O := by
  have hn := annulus_ne_zero hi hs he hy
  refine N.base y _ hy _ hu ?_
  rw [← rayGauss_eq hi hs he hn,rayGauss,NormedSpace.norm_smul_normalize]

include hξ₀

private theorem shell_restrict (B : E n → Blade n k) :
    (∫ y in N.O, ⟪insertOne (fderiv ℝ (fun x => ‖gradient (potential K) x‖) y)
      (B y),(annulus K 1 2).indicator (shellTest K ξ) y⟫) =
      ∫ y in annulus K 1 2, shellPair K ξ B y := by
  have hq (y) : ⟪insertOne (fderiv ℝ (fun x => ‖gradient (potential K) x‖) y)
      (B y),(annulus K 1 2).indicator (shellTest K ξ) y⟫ =
      (annulus K 1 2).indicator (shellPair K ξ B) y := by
    by_cases hy : y ∈ annulus K 1 2
    · rw [indicator_of_mem hy,indicator_of_mem hy,shellPair]
    · rw [indicator_of_notMem hy,indicator_of_notMem hy,inner_zero_right]
  simp_rw [hq]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    integral_indicator (compact_annulus hi hs he).measurableSet]
  intro y hy
  by_cases hm : y ∈ annulus K 1 2
  · have hu : normal K (Boundary.radial K y) ∈ Jᶜ :=
      fun hu => hy (shell_inside N hi hs he hm hu)
    simp only [indicator_of_mem hm,shellPair,shellTest,hξ₀ hu,Pi.zero_apply,
      map_zero,smul_zero,inner_zero_right]
  · exact indicator_of_notMem hm _

variable [Fact (finrank ℝ (E n) = n-1+1)]

include hξ in
theorem shell_limit (hk : 1 ≤ k) (ha : Controlled (potential K) α g)
    (a : A) (η : closedForms (𝓡 (n-1)) A k) (heq : EqOn α (weakPull N.Γ (pull a η)) N.W) :
    Tendsto (fun h => ∫ y in annulus K 1 2, shellPair K ξ (ambient (potential K) h α) y)
      (𝓝[>] 0) (𝓝 (∫ y in annulus K 1 2, shellPair K ξ (raw α) y)) := by
  cases k with
  | zero => omega
  | succ k =>
    classical
    have H := gauge_potential hi hs he
    let b := (annulus K 1 2).indicator (shellTest K ξ)
    have hj := compact_annulus hi hs he
    have hc := shellTest_continuous hi hs he hξ
    have hm : Measurable b := hc.measurable_piecewise continuousOn_const hj.measurableSet
    obtain ⟨M,hM⟩ := hj.exists_bound_of_continuousOn hc
    have hb : ∀ y ∈ N.O, ‖b y‖ ≤ |M| := by
      intro y _
      by_cases hy : y ∈ annulus K 1 2
      · rw [show b y = _ from indicator_of_mem hy (shellTest K ξ)]
        exact (hM y hy).trans (le_abs_self M)
      · simp [b,hy]
    have hl := field_limit N H ha a η heq hm ⟨_,hb⟩
    obtain ⟨C,hC⟩ := raw_bound ha
    have hi' := shellPair_integrable hi hs he hξ (raw_measurable ha.measurable) ⟨C,fun _ _ => hC _⟩
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine (tendsto_zero_iff_norm_tendsto_zero.mp hl).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : 0 < h := hh
    have hi'' := shellPair_integrable hi hs he hξ (H.ambient_measurable hh' ha.measurable)
      (H.ambient_bound hh' ha.bounded hj)
    rw [shell_restrict N hi hs he hξ₀ (fun y => ambient (potential K) h α y - raw α y),
      ← integral_sub hi'' hi']
    simp only [shellPair,insertOne_linear,inner_sub_left]

include hξ in
theorem boundary_limit (hn : 2 ≤ n) (hk : 1 ≤ k) (ha : Controlled (potential K) α g)
    (a : A) (η : closedForms (𝓡 (n-1)) A k) (heq : EqOn α (weakPull N.Γ (pull a η)) N.W) :
    Tendsto (fun h => ∫ z, ⟪curvature Y k z.2 (average (potential K) h α z.1),ξ z.1⟫ ∂joint K)
      (𝓝[>] 0) (𝓝 (∫ y in annulus K 1 2, shellPair K ξ (raw α) y)) := by
  refine (shell_limit N hi hs he hξ hξ₀ hk ha a η heq).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (average_identity hn hi hs he (show 0 < h from hh) ha hξ).symm

end
end Dar.Gibbs
