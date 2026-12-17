module

public import Dar.ActionMinimum

@[expose] public section

/-!
# Local mixed tests on a compact set of normals

A continuous cutoff retains the full weight on the prescribed compact
set. Its support lies in a shrinking closed neighborhood. Continuity
of the integral from above allows mass on the frontier of the set.
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Topology Metric
open scoped RealInnerProductSpace Pointwise ENNReal Manifold

namespace Dar.Boundary.Smoothing
open Competitor Vanishing

variable {n k : ℕ} [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]
  {H Y : ConvexBody (E n)} {s : ℝ} {T : Set (U n)} {f : U n → ℝ}

theorem minimum_of_local_mixed (hn : 2 ≤ n) (hs : 0 < s) (he : H = Y+s • unitBall n)
    (hi : (interior (H:Set (E n))).Nonempty) {A D : Opens (U n)} (hd : D ≤ A)
    (hk : 1 ≤ k) (φ : Module.Dual ℝ (singularGroup k A)) (hT : IsCompact T)
    (ht : T ⊆ D) (hf : Continuous f) (hp : ∀ u ∈ D, 0 < f u) {g : U n × E n → ℝ}
    (hg : ∀ J : Set (U n), IsCompact J → J ⊆ D → IntegrableOn g (Prod.fst ⁻¹' J) (joint H))
    (hg₀ : ∀ᵐ z ∂joint H, z.1 ∈ D → 0 ≤ g z)
    (hm : ∀ J : Set (U n), IsCompact J → J ⊆ D → ∀ q : U n → ℝ,
      Continuous q → (∀ u, 0 ≤ q u) → EqOn q 0 Jᶜ → (∀ u ∈ D, q u ≤ (f u)^(k+1)) →
      ∃ C : ℝ, ∀ ξ : closedForms (𝓡 (n-1)) A k, ∀ ε : ℝ, 0 < ε →
        ∃ η : closedForms (𝓡 (n-1)) A k, periods (𝓡 (n-1)) A hk η = φ ∧
          action H Y q univ (normalVector η) ≤ C ∧
          (∫ z, mixed Y q η ξ z ∂joint H) ≤
            Real.sqrt ((∫ z in Prod.fst ⁻¹' J, g z ∂joint H) *
              action H Y q univ (normalVector ξ)) + ε) :
    minimum H Y f T hk φ ≤ ENNReal.ofReal (∫ z in Prod.fst ⁻¹' T, g z ∂joint H) := by
  obtain ⟨r,hr,hr'⟩ := hT.exists_cthickening_subset_open D.isOpen ht
  obtain ⟨d,ha,hp',hl⟩ := exists_seq_strictAnti_tendsto' hr
  let J := fun i => cthickening (d i) T
  let W := fun i => (Prod.fst ⁻¹' J i : Set (U n × E n))
  have hc (i) : IsCompact (J i) := hT.cthickening
  have hj (i) : J i ⊆ D := (cthickening_mono (hp' i).2.le T).trans hr'
  have hw (i) : MeasurableSet (W i) := measurable_fst (hc i).measurableSet
  have hw' : Antitone W := fun _ _ h => preimage_mono (cthickening_mono (ha.antitone h) T)
  have hwT : ⋂ i, W i = Prod.fst ⁻¹' T := by
    refine Subset.antisymm ?_ (subset_iInter fun _ => preimage_mono (self_subset_cthickening T))
    intro z hz
    by_contra h
    have hz' : z.1 ∉ closure T := by rw [hT.isClosed.closure_eq]; exact h
    obtain ⟨i,hi⟩ := (hl.eventually (eventually_notMem_cthickening_of_infEDist_pos hz')).exists
    exact hi (mem_iInter.mp hz i)
  have hlim := tendsto_setIntegral_of_antitone hw hw' ⟨0,hg _ (hc 0) (hj 0)⟩
  rw [hwT] at hlim
  apply ge_of_tendsto (ENNReal.tendsto_ofReal hlim)
  refine Eventually.of_forall fun i => ?_
  have hT' : T ⊆ interior (J i) :=
    (self_subset_thickening (hp' i).1 T).trans (thickening_subset_interior_cthickening _ _)
  obtain ⟨χ,h₀,h₁,hχ⟩ := exists_continuous_zero_one_of_isClosed isOpen_interior.isClosed_compl
    hT.isClosed (disjoint_compl_left_iff_subset.mpr hT')
  let q := fun u => χ u * (f u)^(k+1)
  have hq : Continuous q := χ.continuous.mul (hf.pow _)
  have hz : EqOn q 0 (J i)ᶜ := by
    intro u hu
    have hz : χ u = 0 := h₀ (show u ∉ interior (J i) from fun h => hu (interior_subset h))
    simp only [q,hz,zero_mul,Pi.zero_apply]
  have hq₀ (u) : 0 ≤ q u := by
    by_cases hu : u ∈ J i
    · exact mul_nonneg (hχ u).1 (pow_nonneg (hp u (hj i hu)).le _)
    · exact (hz hu).symm.le
  have hq₁ (u) (hu : u ∈ D) : q u ≤ (f u)^(k+1) :=
    mul_le_of_le_one_left (pow_nonneg (hp _ hu).le _) (hχ u).2
  obtain ⟨C,hC⟩ := hm _ (hc i) (hj i) q hq hq₀ hz hq₁
  have hb : 0 ≤ ∫ z in W i, g z ∂joint H := integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem (hw i),ae_restrict_of_ae hg₀] with z hz h
    exact h (hj i hz))
  refine minimum_of_mixed hn hs he hi hk φ hT hq hq₀ (hc i) ((hj i).trans hd) hz ?_ hb hC
  intro u hu
  simp only [q,show χ u = 1 from h₁ hu,one_mul]

end Dar.Boundary.Smoothing
