module

public import Dar.PullbackApproximation
public import Dar.GibbsCommon
public import Dar.ControlledPullback
public import Dar.GibbsUpperPair
public import Dar.GibbsWeightedEnergy
public import Dar.GibbsRepLimit
public import Dar.LocalMixedMinimum

@[expose] public section

/-!
# Approximation in a prescribed period class

First fix a compact patch and a cutoff on the sphere. The bound on
the energy of the representatives is uniform in the smoothing scale.
For each mixed test one may therefore choose the scale first and
then a smooth representative at that scale. Taking the infimum and
shrinking the patch gives the estimate on the original compact set.
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal Manifold
namespace Dar.Boundary.Smoothing
open Competitor Vanishing Gibbs

variable {n : ℕ} [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]
    {K Y : ConvexBody (E n)} {s : ℝ}

set_option maxHeartbeats 800000 in
theorem pullbackApproximation (hn : 2 ≤ n) (hi : (0:E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) : PullbackApproximation K Y := by
  intro A D hDA k hk _ T hT ht f hf hp η v V hv hV g hg hg₁
  have hV' : ∀ z ∈ bundle K, z.1 ∈ D → (V z.2).val = v z.2 ∧ V z.2 ∈ A := by
    intro z hz hu
    obtain ⟨heq,hcone⟩ := hV z hz hu
    obtain ⟨u,hua,c,hc,hcu⟩ := hcone 0 1 le_rfl zero_le_one (by norm_num)
    rw [zero_smul,zero_add,one_smul,←heq] at hcu
    have he' := congrArg NormedSpace.normalize hcu
    rw [normalize_at_unit,NormedSpace.normalize_smul_of_pos hc,normalize_at_unit] at he'
    exact ⟨heq,(show V z.2 = u from Subtype.ext he').symm ▸ hua⟩
  refine minimum_of_local_mixed hn hs he ⟨0,hi⟩ hDA hk (periods (𝓡 (n-1)) A hk η)
    hT ht hf hp hg (hg₁.mono fun _ hz hu => (hz hu).1) ?_
  intro J hJ hJD q hq hqp h₀ hqf
  rcases J.eq_empty_or_nonempty with rfl | ⟨u,hu⟩
  · have hz : q = 0 := funext fun _ => h₀ (by simp)
    subst q
    refine ⟨0,fun ξ ε hε => ⟨η,rfl,?_,?_⟩⟩
    · simp [mixed_self,mixed]
    · simpa [mixed] using hε.le
  let a : A := ⟨u,hDA (hJD hu)⟩
  obtain ⟨N⟩ := hasNeighborhood n hi hs he hDA hJ hJD hv (fun z hz hu => (hV z hz hu).2)
  obtain ⟨α,g',ha,heq⟩ := N.controlled hn hi hs he hf hp a η V hV' g hg hg₁
  obtain ⟨C,_,hC⟩ := weighted_energy hn hi hs he k hq hqp
  let M := C * ∫ y, g' y
  refine ⟨M+1,fun ξ ε hε => ?_⟩
  have ht' := Gibbs.mixed_bound N hn hi hs he a η heq hJ hJD hDA hq hqp h₀ hqf
    V hV' g (hg J hJ hJD) hg₁ hk ha ξ hε
  have hpos : ∀ᶠ h in 𝓝[>] (0:ℝ), h ∈ Ioc 0 N.h₀ := Ioc_mem_nhdsGT N.h_pos
  obtain ⟨h,hh,hh'⟩ := (hpos.and ht').exists
  obtain ⟨e,he',h₁,h₂⟩ := N.rep_limit hn hi hs he hJ (hJD.trans hDA) a η hk hh heq hq h₀ ξ
  have hM : action K Y q univ (average (potential K) h α) < M + 1 :=
    (hC hh.1 ha).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  obtain ⟨i,hi₁,hi₂⟩ := ((h₁.eventually (gt_mem_nhds hM)).and
    (h₂.eventually (gt_mem_nhds hh'))).exists
  exact ⟨e i,he' i,le_of_lt hi₁,le_of_lt hi₂⟩

end Dar.Boundary.Smoothing
