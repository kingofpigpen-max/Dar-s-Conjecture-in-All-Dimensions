module

public import Dar.RayCone
public import Dar.BoundaryShift

@[expose] public section

/-!
# Boundary area and null cones

A set on the boundary with an interior viewpoint is null for boundary
area if the open rays through it are contained in a volume null set.
-/

open MeasureTheory Metric Set Convex ConvexBody Filter Topology
open scoped Pointwise NNReal ENNReal RealInnerProductSpace

namespace Dar.Boundary
open Competitor

variable {n : ℕ} {Y : ConvexBody (E n)} {s : ℝ}


variable {K : ConvexBody (E n)} {p : E n → Prop} {D : Set (E n)}

private theorem surface_cone_origin (hn : 2 ≤ n)
    (hi : (0 : E n) ∈ interior (K : Set (E n))) (hm : MeasurableSet {x | p x})
    (hD : volume D = 0) (h : ∀ x ∈ frontier (K : Set (E n)), ¬p x →
      ∀ t : ℝ, 0 < t → t • x ∈ D) : ∀ᵐ x ∂surf K, p x := by
  have hmap := measurableEmbedding_radialBoundaryMap K.isCompact K.convex hi
  rw [surf,euclideanHausdorffMeasure_restrict_frontier_eq_map_radial hn
    K.isCompact K.convex hi,hmap.ae_map_iff]
  apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  rw [ae_iff]
  let R := radialBoundaryMap (K : Set (E n))
  have hm' : MeasurableSet {u | ¬p (R u)} := hmap.measurable hm.compl
  have he : Rolling.sector {u | ¬p (R u)} 1 ⊆ D := by
    intro x hx
    rw [Rolling.sector,Set.mem_smul] at hx
    obtain ⟨r,⟨hr,_⟩,_,⟨u,hu,rfl⟩,rfl⟩ := hx
    have ht := (isStarBody_of_isCompact_convex K.isCompact K.convex hi).radialFun_pos
      (ne_zero_of_mem_unit_sphere u)
    have hf : R u ∈ frontier (K : Set (E n)) :=
      (isOuterNormal_radialGaussMap K hi u).mem_frontier
    have hh := h _ hf hu _ (div_pos hr ht)
    rw [show R u = _ from radialBoundaryMap_def _ u,smul_smul,div_mul_cancel₀ _ ht.ne'] at hh
    exact hh
  have hv := Rolling.spherical_sector hm' (show (0 : ℝ) < 1 by norm_num)
  rw [measure_mono_null he hD,mul_zero,one_pow,ENNReal.ofReal_one,one_mul] at hv
  exact hv.symm

theorem surface_cone (hn : 2 ≤ n) {a : E n}
    (hi : a ∈ interior (K : Set (E n))) (hm : MeasurableSet {x | p x})
    (hD : volume D = 0) (h : ∀ x ∈ frontier (K : Set (E n)), ¬p x →
      ∀ t : ℝ, 0 < t → t • (x - a) ∈ D) : ∀ᵐ x ∂surf K, p x := by
  have h₀ : (0 : E n) ∈ interior ((-a +ᵥ K) : Set (E n)) := by
    rw [coe_vadd,interior_vadd]
    exact ⟨a,hi,neg_add_cancel _⟩
  have ha : ∀ᵐ y ∂surf (-a +ᵥ K), p (a+y) := by
    refine surface_cone_origin hn h₀ (measurable_const.add measurable_id hm) hD ?_
    intro y hy hp t ht
    have hy' : a + y ∈ frontier (K : Set (E n)) := by
      rw [← frontier_shift K (-a)]
      simpa using hy
    simpa using h _ hy' hp t ht
  have hs := surf_shift K (-a)
  rw [← hs.map_eq] at ha
  filter_upwards [ae_of_ae_map hs.measurable.aemeasurable ha] with x hx
  simpa using hx

end Dar.Boundary
