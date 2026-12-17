module

public import Dar.AreaSampling
public import Dar.AreaLimit
public import Dar.AreaApprox
public import Dar.FacetDensity

@[expose] public section

/-!
# Brunn–Minkowski for surface area densities

Use the same nearest-point maps for both area measures. Each discrete
approximation dominates its image measure, so the inequality on facets
can be applied directly to the two masses of each cell.
-/

open MeasureTheory Set Convex Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Dar
open Competitor

variable {j : ℕ} {K L : ConvexBody (E (j+1))}

private theorem cell_approx (hj : 1 ≤ j) (hK : 0 ∈ interior (K : Set (E (j+1))))
    (a : ℕ → SimpleFunc (U (j+1)) (U (j+1)))
    (ha : ∀ u, Tendsto (fun i => a i u) atTop (𝓝 u)) :
    ∃ P : ℕ → ConvexBody (E (j+1)), Tendsto P atTop (𝓝 K) ∧
      (∀ i, IsPolytope (P i : Set (E (j+1)))) ∧
      ∀ i v, (ConvexBody.areaMeasure j K).real (a i ⁻¹' {v}) ≤
        (ConvexBody.areaMeasure j (P i)).real {v} := by
  obtain ⟨σ,fi,hfin,hbal,hspan,hw,hg⟩ := Sampling.discretize (Nat.succ_pos j)
    (ConvexBody.areaMeasure j K) (ConvexBody.integral_coe_areaMeasure_eq_zero j K) a ha
  obtain ⟨P,hp,hs⟩ := areaApprox (by omega : 2 ≤ j+1) hK σ hfin hbal hspan hw
  refine ⟨P,hp,fun i => (hs i).2.1,fun i v => ?_⟩
  have he : ConvexBody.areaMeasure j (P i) = σ i := (hs i).2.2
  rw [he, Measure.real, Measure.real, ← Measure.map_apply (a i).measurable (measurableSet_singleton v)]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (hg i _)

theorem surface_density (hj : 1 ≤ j)
    (hK : 0 ∈ interior (K : Set (E (j+1)))) (hL : 0 ∈ interior (L : Set (E (j+1))))
    (Z : Measure (U (j+1))) [IsFiniteMeasure Z]
    (hx : area K ≪ Z) (hy : area L ≪ Z) (ht : area (K+L) ≪ Z) :
    ∀ᵐ u ∂Z, (((area K).rnDeriv Z u).toReal ^ (j : ℝ)⁻¹ +
      ((area L).rnDeriv Z u).toReal ^ (j : ℝ)⁻¹) ^ j ≤ ((area (K+L)).rnDeriv Z u).toReal := by
  classical
  have hD : 0 ∈ interior (↑(K+L) : Set (E (j+1))) := by
    rw [ConvexBody.coe_add]
    exact (interior_maximal (add_subset_add interior_subset interior_subset)
      isOpen_interior.add_right) ⟨0,hK,0,hL,zero_add _⟩
  simp only [area, lpSurfaceAreaMeasure_one_eq_areaMeasure (Nat.succ_pos j) K hK,
    lpSurfaceAreaMeasure_one_eq_areaMeasure (Nat.succ_pos j) L hL,
    lpSurfaceAreaMeasure_one_eq_areaMeasure (Nat.succ_pos j) (K+L) hD] at hx hy ht ⊢
  obtain ⟨a,ha⟩ := Sampling.grid (Nat.succ_pos j)
  obtain ⟨P,hp,cp,ap⟩ := cell_approx hj hK a ha
  obtain ⟨Q,hq,cq,aq⟩ := cell_approx hj hL a ha
  apply area_density_limit hj _ _ _ Z hx hy ht
    (fun i => ConvexBody.areaMeasure j (P i + Q i)) (fun i => a i) (fun i => (a i).range)
    (fun i => (a i).measurable) (fun i u => (a i).mem_range_self u) ha
  · intro g hg _
    exact ((ConvexBody.continuous_integral_areaMeasure j ⟨g,hg⟩).tendsto (K+L)).comp (hp.add hq)
  · intro i v _
    have h := FacetDensity.polytope hj (cp i) (cq i) v
    have ne : j ≠ 0 := by omega
    have he := pow_le_pow_left₀ (by positivity) h j
    rw [Real.rpow_inv_natCast_pow measureReal_nonneg ne] at he
    exact le_trans (pow_le_pow_left₀ (by positivity)
      (add_le_add (Real.rpow_le_rpow measureReal_nonneg (ap i v) (inv_nonneg.mpr (Nat.cast_nonneg j)))
        (Real.rpow_le_rpow measureReal_nonneg (aq i v) (inv_nonneg.mpr (Nat.cast_nonneg j)))) j) he

end Dar
