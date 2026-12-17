module

public import Dar.RollingPatch
public import Dar.RollingGauss

@[expose] public section

/-!
# Support inequalities at an intersection

Suppose a support point of the intersection is not a support
point of the first body in the same direction. The point lies
on the second boundary. A direction going strictly inside that
boundary can be tested on the first body alone.
-/

open MeasureTheory Set ConvexBody Filter Topology Metric
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary.Intersection
open Competitor

variable {n : ℕ} {K L C Y : ConvexBody (E n)} {t r β : ℝ} {x y z o : E n} {u v : U n}

theorem inward (ht : 0 < t) (he : L = Y+t • unitBall n)
    (hv : (v,x) ∈ bundle L) (hz : ⟪z-x,v.val⟫ < 0) :
    ∃ a ∈ Ioo (0:ℝ) 1, (1-a) • x + a • z ∈ L := by
  subst L
  obtain ⟨h₁,h₂⟩ := parallel_point ht.le hv
  let d := z-x
  have h0 : 2*t*⟪d,v.val⟫ + (0:ℝ)*‖d‖^2 < 0 := by
    rw [zero_mul,add_zero]
    exact mul_neg_of_pos_of_neg (by positivity) hz
  have hh : ∀ᶠ a : ℝ in 𝓝[>] 0, 2*t*⟪d,v.val⟫ + a*‖d‖^2 < 0 :=
    (show Continuous (fun a : ℝ => 2*t*⟪d,v.val⟫ + a*‖d‖^2) by fun_prop).continuousWithinAt
      |>.tendsto |>.eventually (gt_mem_nhds h0)
  obtain ⟨a,ha,hb⟩ := (Eventually.and (show ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Ioo (0:ℝ) 1 from
    Ioo_mem_nhdsGT zero_lt_one) hh).exists
  have hbound : ‖t • v.val + a • d‖ ≤ t := by
    have hs := mul_neg_of_pos_of_neg ha.1 hb
    have hsq : ‖t • v.val + a • d‖^2 ≤ t^2 := by
      rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,real_inner_comm d v.val,
        norm_smul,norm_smul,Real.norm_of_nonneg ht.le,Real.norm_of_nonneg ha.1.le,
        mem_sphere_zero_iff_norm.mp v.property]
      linarith
    nlinarith [norm_nonneg (t • v.val + a • d)]
  refine ⟨a,ha,?_⟩
  change _ ∈ (↑(Y+t • unitBall n) : Set (E n))
  rw [coe_add,coe_smul,coe_unitBall]
  refine ⟨nearest Y x,h₂.1,_,⟨t⁻¹ • (t • v.val + a • d),?_,rfl⟩,?_⟩
  · rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (inv_pos.mpr ht).le,
      inv_mul_le_iff₀ ht,mul_one]
    exact hbound
  · dsimp only
    rw [smul_inv_smul₀ ht.ne',← add_assoc,← h₁]
    unfold d
    module

theorem inward_test (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (ht : 0 < t) (he : L = Y+t • unitBall n) (hu : (u,x) ∈ bundle C)
    (hv : (v,x) ∈ bundle L) (hz : z ∈ K) (hn : ⟪z-x,v.val⟫ < 0) :
    ⟪z-x,u.val⟫ ≤ 0 := by
  obtain ⟨a,ha,hh⟩ := inward ht he hv hn
  have hk := K.convex (hi.subset hu.1).1 hz (sub_nonneg.mpr ha.2.le) ha.1.le (sub_add_cancel _ _)
  have h := C.inner_le_innerSupportFun u.val (hi.symm.subset ⟨hk,hh⟩)
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,← show ⟪x,u.val⟫ = C.innerSupportFun u.val from hu.2] at h
  dsimp only at h
  rw [inner_sub_left]
  apply nonpos_of_mul_nonpos_right _ ha.1
  linarith

theorem active_second (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (hu : (u,x) ∈ bundle C) (hy : y ∈ K) (hn : 0 < ⟪y-x,u.val⟫) :
    x ∈ frontier (L : Set (E n)) := by
  refine ⟨subset_closure (hi.subset hu.1).2,fun hx => ?_⟩
  have hm : ∀ᶠ a : ℝ in 𝓝[>] 0, (1-a) • x + a • y ∈ interior (L : Set (E n)) := by
    apply (show Continuous (fun a : ℝ => (1-a) • x + a • y) by fun_prop).continuousWithinAt.tendsto.eventually
    exact isOpen_interior.eventually_mem (by simpa)
  obtain ⟨a,ha,hb⟩ := (Eventually.and (show ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Ioo (0:ℝ) 1 from
    Ioo_mem_nhdsGT zero_lt_one) hm).exists
  have hk := K.convex (hi.subset hu.1).1 hy (sub_nonneg.mpr ha.2.le) ha.1.le (sub_add_cancel _ _)
  have h := C.inner_le_innerSupportFun u.val (hi.symm.subset ⟨hk,interior_subset hb⟩)
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,← show ⟪x,u.val⟫ = C.innerSupportFun u.val from hu.2] at h
  dsimp only at h
  rw [inner_sub_left] at hn
  linarith [mul_pos ha.1 hn]

end Dar.Boundary.Intersection
