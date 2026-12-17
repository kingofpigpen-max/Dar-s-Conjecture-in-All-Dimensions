module

public import Dar.GraphMatching
public import Dar.GraphMeans

@[expose] public section

/-!
# Contact identities for triples

For a fixed pair of end parameters, the displacements and the
centered heights of the matched contact points both interpolate.
The heights are taken with respect to a fixed supporting normal.
-/

open Set ConvexBody Filter Topology MeasureTheory Module
open scoped RealInnerProductSpace Pointwise

namespace Dar.Boundary.Chart
open Competitor Sections

variable {n j : ℕ} [NeZero j] {F : Frame n j} {K L Y : ConvexBody (E n)}
  {s : ℝ} {u v : U n} {x y z o : ℝ × F.Vᗮ}
  {B : ℝ × F.Vᗮ → E j →L[ℝ] E j}

variable {D A : Set (U n)} {δ : ℝ}

namespace Frame

theorem between (h : Site F K L A δ) (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (hd : D ⊆ A) (hu : u ∈ D)
    (hx : ∀ v ∈ D, x ∈ F.domain K L v) (hy : ∀ v ∈ D, y ∈ F.domain K L v) :
    Contact.Between D (F.centered K L u (midpoint ℝ x y)) (F.centered K L u x)
      (F.centered K L u y) := by
  intro v hv
  have hi := h.transverse _ (hd hu)
  have hj := h.transverse _ (hd hv)
  have ht {z} (hz : ∀ w ∈ D, z ∈ F.domain K L w) :=
    match_graph hs hk hi hj (h.positive _ (hd hu)) (h.positive _ (hd hv)) (hz u hu) (hz v hv)
  have hp (w : U n) (hw : w ∈ D) : F.sectionPoint K L w (midpoint ℝ x y) =
      midpoint ℝ (F.sectionPoint K L w x) (F.sectionPoint K L w y) := by
    simp only [midpoint_eq_smul_add,invOf_eq_inv,smul_add]
    exact point_pair (h.transverse _ (hd hw)) (hx w hw) (hy w hw)
      (by norm_num) (by norm_num) (by norm_num)
  refine ⟨(ht hx).1,(ht hy).1,?_,?_⟩
  · rw [centered_middle hi hj (hx u hu) (hy u hu) (hx v hv) (hy v hv),
      midpoint_eq_smul_add,invOf_eq_inv,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  · have hm (w : U n) (hw : w ∈ D) :=
      (F.convex_domain K L w).midpoint_mem (hx w hw) (hy w hw)
    simp only [centered,(ht hx).2.1,(ht hy).2.1,(ht hm).2.1,hp u hu,hp v hv]
    simp only [midpoint_eq_smul_add,invOf_eq_inv,inner_sub_right,real_inner_smul_right,inner_add_right]
    ring

theorem interpolates (h : Site F K L A δ) (hd : D ⊆ A) (hu : u ∈ D)
    (hx : ∀ v ∈ D, x ∈ F.domain K L v) (hy : ∀ v ∈ D, y ∈ F.domain K L v)
    {τ : ℝ} (ht : τ ∈ Ioo (0:ℝ) 1) :
    Contact.Interpolates D (F.centered K L u x) (F.centered K L u y)
      (F.centered K L u ((1-τ) • x + τ • y)) τ :=
  fun v hv => centered_pair (h.transverse _ (hd hu)) (h.transverse _ (hd hv))
    (hx u hu) (hy u hu) (hx v hv) (hy v hv) (sub_pos.mpr ht.2) ht.1 (sub_add_cancel 1 τ)

theorem Trace.rank (h : F.Trace K L u B) (ho : o ∈ F.domain K L u) (hx : F.Seen K L u x) :
    finrank ℝ (plane F.vertical (LinearMap.range (B o).toLinearMap)) =
    finrank ℝ (LinearMap.range (F.sample K L u x).toLinearMap) := by
  rw [← (planeEquiv (F.direction_pos h.pos).2 (h.tangent ho hx)).toLinearEquiv.finrank_eq,
    h.joint.range_eq ho hx.1,h.eq (x:=x) hx]

theorem aligned (h : Site F K L A δ) (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (hd : D ⊆ A) (hu : u ∈ D)
    (hx : ∀ v ∈ D, F.Seen K L v x) (hy : ∀ v ∈ D, F.Seen K L v y)
    (hz : ∀ v ∈ D, F.Seen K L v (midpoint ℝ x y))
    (ht : ∀ v ∈ D, ∃ C, F.Trace K L v C) {E : Submodule ℝ (base F.vertical)}
    (he : ∀ v ∈ D, finrank ℝ (LinearMap.range (F.sample K L v x).toLinearMap) ≤ finrank ℝ E) :
    Contact.Aligned D E (F.centered K L u (midpoint ℝ x y)) (F.centered K L u x)
      (F.centered K L u y) := by
  intro v hv
  obtain ⟨C,hC⟩ := ht v hv
  have hb := he v hv
  rw [← hC.eq (x:=x) (hx v hv)] at hb
  exact hC.matched hs hk (h.transverse _ (hd hu)) (h.positive _ (hd hu)) (hx u hu).1
    (hy u hu).1 (hx v hv) (hy v hv) (hz v hv) hb v rfl

end Frame
end Dar.Boundary.Chart
