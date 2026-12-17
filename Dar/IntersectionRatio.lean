module

public import Dar.IntersectionInward

@[expose] public section

/-!
# Comparing the normals

Use a point y of K strictly beyond the support plane to C. The ratio
of the two positive displacements along u and v is a valid comparison
coefficient on all of C. This only uses the inward test on K.
-/

open MeasureTheory Set ConvexBody Filter Topology Metric
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary.Intersection
open Competitor

variable {n : ℕ} {K L C Y : ConvexBody (E n)} {t r β : ℝ} {x y z o : E n} {u v : U n}

private theorem displacement (x y z a : E n) {p q : ℝ} (h : p+q=1) :
    ⟪p • y + q • z-x,a⟫ = p * ⟪y-x,a⟫ + q * ⟪z-x,a⟫ := by
  rw [show p • y + q • z-x = p • (y-x)+q • (z-x) by rw [show q = 1-p by linarith]; module,
    inner_add_left,real_inner_smul_left,real_inner_smul_left]

theorem facing (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (ht : 0 < t) (he : L = Y+t • unitBall n) (ho : o ∈ interior (C : Set (E n)))
    (hu : (u,x) ∈ bundle C) (hv : (v,x) ∈ bundle L)
    (hz : z ∈ K) (hn : ⟪z-x,v.val⟫ ≤ 0) : ⟪z-x,u.val⟫ ≤ 0 := by
  have hl := interior_mono (show (C : Set (E n)) ⊆ L from hi.subset.trans inter_subset_right) ho
  have hs : ⟪o-x,v.val⟫ < 0 := by
    rw [inner_sub_left,show ⟪x,v.val⟫ = h L v from hv.2]
    exact sub_neg.mpr (interior_lt_h hl v)
  have hm : ∀ᶠ a in 𝓝[>] (0:ℝ), ⟪(1-a) • z+a • o-x,u.val⟫ ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with a ha
    apply inward_test hi ht he hu hv
    · exact K.convex hz (hi.subset (interior_subset ho)).1 (sub_nonneg.mpr ha.2.le)
        ha.1.le (sub_add_cancel _ _)
    rw [displacement _ _ _ _ (sub_add_cancel _ _)]
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr ha.2.le) hn) (mul_neg_of_pos_of_neg ha.1 hs)
  have hh : Continuous (fun a : ℝ => ⟪(1-a) • z+a • o-x,u.val⟫) := by fun_prop
  simpa using le_of_tendsto hh.continuousWithinAt.tendsto hm

theorem ratio (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (ht : 0 < t) (he : L = Y+t • unitBall n) (ho : o ∈ interior (C : Set (E n)))
    (hu : (u,x) ∈ bundle C) (hv : (v,x) ∈ bundle L)
    (hy : y ∈ K) (hn : 0 < ⟪y-x,u.val⟫) :
    0 < ⟪y-x,v.val⟫ ∧ ∀ z ∈ C, ⟪z-x,u.val⟫ ≤
      (⟪y-x,u.val⟫ / ⟪y-x,v.val⟫) * ⟪z-x,v.val⟫ := by
  have hp : 0 < ⟪y-x,v.val⟫ := lt_of_not_ge fun hh => hn.not_ge (facing hi ht he ho hu hv hy hh)
  refine ⟨hp,?_⟩
  intro z hz
  have hq : ⟪z-x,v.val⟫ ≤ 0 := by
    rw [inner_sub_left,show ⟪x,v.val⟫ = L.innerSupportFun v.val from hv.2]
    exact sub_nonpos.mpr (L.inner_le_innerSupportFun _ (hi.subset hz).2)
  let c := ⟪y-x,v.val⟫ - ⟪z-x,v.val⟫
  have hc : 0 < c := sub_pos.mpr (hq.trans_lt hp)
  let a := -⟪z-x,v.val⟫ / c
  let b := ⟪y-x,v.val⟫ / c
  have hab : a+b=1 := by
    unfold a b
    rw [← add_div,neg_add_eq_sub,div_self hc.ne']
  have hk : a • y+b • z ∈ K :=
    K.convex hy (hi.subset hz).1 (div_nonneg (neg_nonneg.mpr hq) hc.le)
      (div_nonneg hp.le hc.le) hab
  have hz' : ⟪a • y+b • z-x,v.val⟫ ≤ 0 := by
    rw [displacement _ _ _ _ hab]
    unfold a b
    exact le_of_eq (by ring)
  have hh := facing hi ht he ho hu hv hk hz'
  rw [displacement _ _ _ _ hab] at hh
  unfold a b at hh
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_le_iff₀ hc,zero_mul] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith

end Dar.Boundary.Intersection
