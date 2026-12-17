module

public import Dar.LocalCharts

@[expose] public section

open Set MeasureTheory ConvexBody Module
open scoped Pointwise

namespace Dar.Boundary.Chart
open Competitor

variable {n k r : ℕ} {w x y a b s t : ℝ} {K L A B Y Z : ConvexBody (E n)}

/-!
# The reference sum of the generators

At every interior parameter the direction spaces of the exposed
faces agree with those for the sum of the generators. Their area
measures have the same null sets.
-/

theorem blend_pair (K L : ConvexBody (E n)) (hw : w ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    (1-w) • blend K L x + w • blend K L y = blend K L ((1-w)*x+w*y) := by
  have hz : (1-w)*x+w*y ∈ Ioo (0:ℝ) 1 :=
    convex_Ioo _ _ hx hy (sub_nonneg.mpr hw.2.le) hw.1.le (by ring)
  apply eq_iff_forall_innerSupportFun_sphere_eq.mpr
  intro u
  rw [innerSupportFun_add,innerSupportFun_smul (sub_nonneg.mpr hw.2.le),innerSupportFun_smul hw.1.le]
  change (1-w)*h _ u + w*h _ u = h _ u
  rw [blend_support _ _ hx,blend_support _ _ hy,blend_support _ _ hz]
  ring

theorem dilate_direction (K Y : ConvexBody (E n)) (ha : 0 < a) (u : U n) :
    (affineSpan ℝ (exposed K u)).direction ≤
      (affineSpan ℝ (exposed (a • K + Y) u)).direction := by
  obtain ⟨w,hw,hw'⟩ := Y.exists_mem_inner_eq_innerSupportFun u.val
  have hv (v) (hv : v ∈ exposed K u) : a • v + w ∈ exposed (a • K+Y) u := by
    rw [exposed_add,exposed_smul K u ha]
    exact ⟨_,⟨v,hv,rfl⟩,w,⟨hw,hw'⟩,rfl⟩
  rw [direction_affineSpan,direction_affineSpan,vectorSpan,Submodule.span_le]
  rintro _ ⟨y,hy,z,hz,rfl⟩
  have hh : a • y + w - (a • z + w) ∈ vectorSpan ℝ (exposed (a • K+Y) u) :=
    vsub_mem_vectorSpan ℝ (hv y hy) (hv z hz)
  rw [add_sub_add_right_eq_sub,← smul_sub] at hh
  change y-z ∈ vectorSpan ℝ (exposed (a • K+Y) u)
  simpa only [inv_smul_smul₀ ha.ne',vsub_eq_sub] using
    (vectorSpan ℝ (exposed (a • K+Y) u)).smul_mem a⁻¹ hh

theorem blend_direction (K L : ConvexBody (E n)) (hx : x ∈ Ioo (0:ℝ) 1) (u : U n) :
    (affineSpan ℝ (exposed (blend K L x) u)).direction =
      (affineSpan ℝ (exposed (K+L) u)).direction := by
  apply le_antisymm
  · simpa only [one_smul,blend_complement K L hx] using
      dilate_direction (blend K L x) (blend K L (1-x)) zero_lt_one u
  · obtain ⟨d,C,hd,he⟩ := blend_part K L hx
    rw [he]
    exact dilate_direction _ _ hd _

theorem scaled_parallel (hs : 0 < s) (he : K = Y+s • unitBall n)
    (ha : 0 < a) (he' : K = a • A) :
    A = a⁻¹ • Y+(a⁻¹*s) • unitBall n := by
  rw [← unscale_body ha he',he]
  apply eq_iff_forall_innerSupportFun_sphere_eq.mpr
  intro u
  simp only [innerSupportFun_add,innerSupportFun_smul (inv_pos.mpr ha).le,
    innerSupportFun_smul hs.le,innerSupportFun_smul (mul_pos (inv_pos.mpr ha) hs).le]
  ring

theorem parallel_interior (hs : 0 < s) (he : K = Y+s • unitBall n) :
    (interior (K : Set (E n))).Nonempty := by
  rw [he,add_comm]
  exact Ellipsoid.full_add (dilate_interior hs ⟨0,zero_mem_interior_unitBall _⟩) _

variable [NeZero n] {η : Measure (U n)}

theorem blend_reference (hn : 2 ≤ n) (hx : x ∈ Ioo (0:ℝ) 1)
    (hi : (interior (↑(K+L) : Set (E n))).Nonempty)
    (h : (joint (blend K L x)).map Prod.fst ≪ η) : (joint (K+L)).map Prod.fst ≪ η := by
  obtain ⟨d,C,hd,he⟩ := blend_part K L hx
  rw [he] at h
  have hi' := dilate_interior hd hi
  exact unscale_ac hn hi' hd rfl ((Measure.absolutelyContinuous_of_le (joint_mono hn hi' C)).trans h)

end Dar.Boundary.Chart
