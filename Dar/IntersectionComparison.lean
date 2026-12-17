module

public import Dar.IntersectionChain
public import Dar.IntersectionTest
public import Dar.LevelOrigin

@[expose] public section

/-!
# Passage from the parallel bodies to the intersection

First fix the higher level. Every representative is bounded on its
closure, so the error at the edge tends to zero for that representative.
The compact set in the conclusion was chosen before the representative.
-/

open MeasureTheory Set ConvexBody Filter Topology Metric
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary.Intersection
open Competitor

variable {n : ℕ} {K L C Y : ConvexBody (E n)} {t r β : ℝ} {x y z o : E n} {u v : U n}

open Module Vanishing TauCeti TopologicalSpace
open scoped Manifold

variable [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]
  {k : ℕ} {X : ConvexBody (E n)} {s a ε : ℝ} {S : Set (U n)}

/-- The two approximation statements for bodies with a ball summand. -/
structure Estimates (n : ℕ) [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)] : Prop where
  comparison : ∀ {H Z B A : ConvexBody (E n)} {r s : ℝ},
    0 < r → H = B+r • unitBall n → 0 < s → Z = A+s • unitBall n →
    (0 : E n) ∈ interior (H : Set (E n)) → (0 : E n) ∈ interior (Z : Set (E n)) →
    Smoothing.LocalComparison H Z B A
  pullback : ∀ {C : ConvexBody (E n)} {r : ℝ},
    (0 : E n) ∈ interior (C : Set (E n)) → 0 < r →
    Smoothing.PullbackApproximation (C+r • unitBall n) C

theorem Estimates.shifted (H : Estimates n)
    (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L) (ho : o ∈ interior (C : Set (E n)))
    (hs : 0 < s) (he : K = X+s • unitBall n) (ha : 0 < a) (hr : 0 < r) :
    Smoothing.LocalComparison (-o +ᵥ (C+r • unitBall n))
      (a⁻¹ • (-o +ᵥ K)) (-o +ᵥ C) (a⁻¹ • (-o +ᵥ X)) := by
  refine H.comparison hr (body_vadd_left _ _ _).symm (mul_pos (inv_pos.mpr ha) hs) ?_ ?_ ?_
  · rw [he,← body_vadd_left,smul_add,smul_smul]
  · exact Configuration.origin_inside (interior_mono (parallel_subset C r) ho)
  · rw [coe_smul,interior_smul₀ (inv_pos.mpr ha).ne']
    exact ⟨0,Configuration.origin_inside (interior_mono (hi.subset.trans inter_subset_left) ho),
      smul_zero _⟩

set_option maxHeartbeats 800000 in
theorem Estimates.local (H : Estimates n) (hn : 2 ≤ n)
    (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (hC : (0 : E n) ∈ interior (C : Set (E n)))
    (hz : joint C (Prod.fst ⁻¹' edge K L C) = 0)
    (hs : 0 < s) (he : K = X+s • unitBall n) (ht : 0 < t) (hf : L = Y+t • unitBall n)
    (ho : o ∈ interior (C : Set (E n))) (hβ : 1 ≤ β) (hk : 1 ≤ k) (hk' : k ≤ n-3)
    {A : Opens (U n)} (hA : A = domain K C o β)
    (φ : Module.Dual ℝ (singularGroup k A)) (hS : IsCompact S) (hSA : S ⊆ A)
    (hε : 0 < ε) :
    ∃ J : Set (U n), IsCompact J ∧ J ⊆ A ∧
      ∀ η : closedForms (𝓡 (n-1)) A k, periods (𝓡 (n-1)) A hk η = φ →
        Smoothing.minimum K X (gap K C o β) S hk φ ≤ ENNReal.ofReal (β^(n-1-k)+ε) *
          ENNReal.ofReal (∫ z in Prod.fst ⁻¹' J, density Y (gap K C o β) (normalVector η) z
            ∂(joint L).restrict (Prod.snd ⁻¹' interior (K : Set (E n)))) := by
  subst A
  have hK := (show (interior (C : Set (E n))).Nonempty from ⟨0,hC⟩).mono
    (interior_mono (hi.subset.trans inter_subset_left))
  obtain ⟨δ,a,hδ,ha,hconst,hgap⟩ := choose_levels hS hSA hβ hε k (n-1-k)
  have hJ := compact_band K C o a
  have hj : band K C o a ⊆ domain K C o β := band_subset ho ha
  refine ⟨_,hJ,hj,?_⟩
  intro η hη
  obtain ⟨ω,hw,hew⟩ := Smoothing.extend_blade hJ (domain K C o β).isOpen hj
    (normalVector_continuous η)
  obtain ⟨M,hm,hM⟩ := constant_bound (continuous_gap K C o β) hw t
  have hl := tendsto_majorant hn hi hC ht hf hz hJ.measurableSet (continuous_gap K C o β) hw M
  have hh := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hl) (a:=ENNReal.ofReal (β^(n-1-k)+ε))
    (Or.inr ENNReal.ofReal_ne_top)
  have heq : (∫ z in Prod.fst ⁻¹' band K C o a, density Y (gap K C o β) (normalVector η) z
            ∂(joint L).restrict (Prod.snd ⁻¹' interior (K : Set (E n)))) =
      ∫ z in Prod.fst ⁻¹' band K C o a, density Y (gap K C o β) ω z
            ∂(joint L).restrict (Prod.snd ⁻¹' interior (K : Set (E n))) := by
    apply setIntegral_congr_fun (measurable_fst hJ.measurableSet)
    intro z h
    rw [density,density,hew (show z.1 ∈ band K C o a from h)]
  rw [heq]
  apply ge_of_tendsto hh
  filter_upwards [self_mem_nhdsWithin,hgap] with r hr hgr
  obtain ⟨T,hT,hTD,hcomp⟩ :=
    compare_parallel hn hs he hK ho hβ ha hr hδ
      (H.shifted hi ho hs he (show 0 < a by linarith) hr) hk hk' φ hS hSA hgr
  have hb := parallel_upper hn hi ht hf ho hβ ha hr (H.pullback hC hr)
    hk hk' η hw hew hm hM hT hTD
  rw [hη] at hb
  exact hcomp.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hconst) hb)

end Dar.Boundary.Intersection
