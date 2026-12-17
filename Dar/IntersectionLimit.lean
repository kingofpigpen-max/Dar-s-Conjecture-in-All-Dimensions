module

public import Dar.IntersectionMajorant
public import Dar.ParallelLimit

@[expose] public section

/-!
# The limit of the upper energy estimate

The sector integral converges by the change of variables on parallel
rays. The remaining term is a constant times the area of a set of
normals of zero original area.
-/

open MeasureTheory Set ConvexBody Filter Topology Metric
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary.Intersection
open Competitor

variable {n : ℕ} {K L C Y : ConvexBody (E n)} {t r β : ℝ} {x y z o : E n} {u v : U n}

variable {k : ℕ} {J : Set (U n)} {g : U n → ℝ} {ω : U n → Blade n k}

theorem masked_density (C : ConvexBody (E n)) (J : Set (U n))
    (g : U n → ℝ) (ω : U n → Blade n k) :
    (fun z : U n × E n => J.indicator (fun u => (g u)^(k+1)) z.1 *
      ⟪curvature C k z.2 (ω z.1),ω z.1⟫) = (Prod.fst ⁻¹' J).indicator (density C g ω) := by
  funext z
  by_cases h : z.1 ∈ J
  · rw [indicator_of_mem h,indicator_of_mem (mem_preimage.mpr h)]; rfl
  · rw [indicator_of_notMem h,indicator_of_notMem (show z ∉ Prod.fst ⁻¹' J from h),zero_mul]

theorem tendsto_majorant [NeZero n] (hn : 2 ≤ n)
    (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (hC : (0 : E n) ∈ interior (C : Set (E n)))
    (ht : 0 < t) (he : L = Y+t • unitBall n)
    (hz : joint C (Prod.fst ⁻¹' edge K L C) = 0)
    (hJ : MeasurableSet J) (hg : Continuous g) (hw : Continuous ω) (M : ℝ) :
    Tendsto (fun r : ℝ => ∫ z, majorant K L C J g ω M z ∂joint (C+r • unitBall n))
      (𝓝[>] 0) (𝓝 (∫ z in Prod.fst ⁻¹' J, density Y g ω z
        ∂(joint L).restrict (Prod.snd ⁻¹' interior (K : Set (E n))))) := by
  have hb : ∃ b : ℝ, ∀ u, ‖J.indicator (fun u => (g u)^(k+1)) u‖ ≤ b := by
    obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn (hg.pow (k+1)).continuousOn
    refine ⟨|b|,fun u => ?_⟩
    by_cases h : u ∈ J
    · rw [indicator_of_mem h]
      exact (hb _ (mem_univ _)).trans (le_abs_self _)
    · rw [indicator_of_notMem h,norm_zero]
      exact abs_nonneg _
  have hf := tendsto_field_patch hn hi hC ht he (J.indicator (fun u => (g u)^(k+1)))
    (((hg.pow (k+1)).measurable).indicator hJ) hb ω hw
  have hs : MeasurableSet (Prod.fst ⁻¹' J : Set (U n × E n)) := measurable_fst hJ
  rw [masked_density Y J g ω] at hf
  simp only [masked_density C J g ω,setIntegral_indicator hs,← preimage_inter] at hf
  have ha := (vanishing_area hn ⟨0,hC⟩ (measurable_edge K L C) hz).mul_const M
  have hh := hf.add ha
  rw [zero_mul,add_zero,inter_comm (Prod.snd ⁻¹' _)] at hh
  rw [Measure.restrict_restrict hs]
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (majorant_total hn ⟨0,hC⟩ hr hJ hg hw K L M).symm

end Dar.Boundary.Intersection
