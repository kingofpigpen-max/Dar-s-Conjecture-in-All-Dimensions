module

public import Dar.ShellTestApprox
public import Dar.WeightedField

@[expose] public section

/-!
# From a residual on the annulus to a mixed normal integral
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Metric exteriorPower
open scoped ContDiff RealInnerProductSpace Pointwise NNReal Manifold Topology

namespace Dar.Boundary.Smoothing
open Competitor Vanishing Gibbs

noncomputable section

variable {n k : ℕ} [NeZero n]
    {K Y : ConvexBody (E n)} {r R a b h s : ℝ}
    {A : Opens (U n)} {J B D : Set (U n)}

theorem Scale.patch_subset (σ : Scale K A B D a b h) :
    patch K B ⊆ rayDomain K a b D := by
  intro y hy
  simpa [Gibbs.mix] using σ.mix_mem 0 (mem_closedBall_self (smallRadius_pos n).le)
    0 (left_mem_Icc.mpr zero_le_one) y hy

private theorem patch_mem {y : E n} (hy : y ∈ annulus K 1 2)
    (hu : normal K (Boundary.radial K y) ∈ B) : y ∈ patch K B :=
  ⟨⟨le_trans (by norm_num) hy.1,le_trans hy.2 (by norm_num)⟩,hu⟩

theorem shell_difference {ξ : U n → Blade n k} (hz : EqOn ξ 0 Bᶜ)
    (hm : MeasurableSet (patch K B)) (hn : MeasurableSet (annulus K 1 2))
    {V W : E n → Blade n k} (hv : IntegrableOn (shellPair K ξ V) (annulus K 1 2))
    (hw : IntegrableOn (shellPair K ξ W) (annulus K 1 2)) :
    (∫ y in annulus K 1 2, shellPair K ξ V y) -
      (∫ y in annulus K 1 2, shellPair K ξ W y) =
    ∫ y in patch K B,
      ⟪insertOne (fderiv ℝ (fun y => ‖gradient (potential K) y‖) y)
        (V y - W y),shellField K ξ y⟫ := by
  rw [← integral_sub hv hw,← integral_indicator hm,← integral_indicator hn]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  by_cases hy : y ∈ annulus K 1 2
  · rw [indicator_of_mem hy]
    by_cases hp : y ∈ patch K B
    · rw [indicator_of_mem hp,shellField,indicator_of_mem hy,insertOne_linear,inner_sub_left]
      rfl
    · have he : shellTest K ξ y = 0 := shellTest_vanish (hz (fun hu => hp (patch_mem hy hu)))
      simp [indicator_of_notMem hp,shellPair,he]
  · rw [indicator_of_notMem hy]
    by_cases hp : y ∈ patch K B
    · simp [indicator_of_mem hp,shellField,indicator_of_notMem hy]
    · rw [indicator_of_notMem hp]


variable [Fact (finrank ℝ (E n) = n-1+1)] {q : U n → ℝ}

omit [NeZero n] in
theorem Weight.full_field (w : Weight A J q) (ξ : closedForms (𝓡 (n-1)) A k) :
    Continuous (fun u => q u • normalVector ξ u) ∧
    EqOn (fun u => q u • normalVector ξ u) 0 Jᶜ := by
  obtain ⟨v,hv,he⟩ := extend_blade w.compact A.isOpen w.sub (normalVector_continuous ξ)
  constructor
  · apply (w.continuous.smul hv).congr
    intro u
    by_cases hu : u ∈ J
    · exact congrArg (q u • ·) (he hu)
    · change q u • v u = _
      simp only [show q u = 0 from w.zero hu,zero_smul]
  · intro u hu
    simp [show q u = 0 from w.zero hu]

theorem Scale.residual_identity (σ : Scale K A B D a b h)
    (hn : 2 ≤ n) (hi : (0:E n) ∈ interior (K : Set (E n)))
    (hs : 0<s) (he : K=Y+s • unitBall n)
    (hm : MeasurableSet (patch K B)) (hJB : J ⊆ B) (w : Weight A J q)
    (a₀ : A) (η ξ : closedForms (𝓡 (n-1)) A k)
    {α : E n → Gibbs.Form n k} {g : E n → ℝ}
    (ha : Controlled (potential K) α g) (heq : EqOn α (rayForm K a₀ η) (rayDomain K a b D)) :
    (∫ z, q z.1 * ⟪curvature Y k z.2 (average (potential K) h α z.1),normalVector ξ z.1⟫
      ∂joint K) - (∫ z, mixed Y q η ξ z ∂joint K) =
    ∫ y in patch K B,
      ⟪insertOne (fderiv ℝ (fun y => ‖gradient (potential K) y‖) y)
        (ambient (potential K) h α y - raw α y),shellField K (fun u => q u • normalVector ξ u) y⟫ := by
  obtain ⟨hc,hz⟩ := w.full_field ξ
  have ha' := average_identity hn hi hs he σ.positive ha hc
  have hb := ray_identity hn hi hs he ha hc a₀ η (by
    intro y hy hne
    have hu : normal K (Boundary.radial K y) ∈ J := by
      by_contra h
      exact hne (hz h)
    exact ⟨w.sub hu,heq (σ.patch_subset (patch_mem hy (hJB hu)))⟩)
  have ep (v : U n → Blade n k) :
      (∫ z, q z.1 * ⟪curvature Y k z.2 (v z.1),normalVector ξ z.1⟫ ∂joint K) =
      ∫ z, ⟪curvature Y k z.2 (v z.1),q z.1 • normalVector ξ z.1⟫ ∂joint K :=
    integral_congr_ae (Eventually.of_forall fun z => (real_inner_smul_right ..).symm)
  unfold mixed
  rw [ep,ep,ha',hb]
  have H := gauge_potential hi hs he
  have hN := compact_annulus hi hs he
  obtain ⟨C,hC⟩ := raw_bound ha
  exact shell_difference (hz.mono (compl_subset_compl.mpr hJB)) hm hN.measurableSet
    (shellPair_integrable hi hs he hc (H.ambient_measurable σ.positive ha.measurable)
      (H.ambient_bound σ.positive ha.bounded hN))
    (shellPair_integrable hi hs he hc (raw_measurable ha.measurable) ⟨C,fun y _ => hC y⟩)

end
end Dar.Boundary.Smoothing
