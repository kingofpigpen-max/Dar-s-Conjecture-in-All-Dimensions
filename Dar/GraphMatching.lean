module

public import Dar.GraphTrace
public import Dar.GraphVolume
public import Dar.GraphRecenter

@[expose] public section

/-!
# Matching displacements in different sections

At a second normal all the derivative matrices have a common kernel.
Rank and nullity of the map from graph coordinates to the range at
that second normal give the dimension estimate used in the limit.
-/

open Set ConvexBody Filter Topology MeasureTheory Module
open scoped RealInnerProductSpace Pointwise

namespace Dar.Boundary.Chart
open Competitor Sections

variable {n j : ℕ} [NeZero j] {F : Frame n j} {K L Y : ConvexBody (E n)}
  {s : ℝ} {u v : U n} {x y z o : ℝ × F.Vᗮ}
  {B : ℝ × F.Vᗮ → E j →L[ℝ] E j}

namespace Frame

variable {a b : ℝ}

theorem point_pair (hi : InjOn F.index (exposed (K+L) u))
    (hx : x ∈ F.domain K L u) (hy : y ∈ F.domain K L u)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    F.sectionPoint K L u (a • x+b • y) =
      a • F.sectionPoint K L u x + b • F.sectionPoint K L u y := by
  simp only [sectionPoint,contact_pair hi hx hy ha hb hab,map_add,map_smul]

theorem centered_pair (hu : InjOn F.index (exposed (K+L) u))
    (hv : InjOn F.index (exposed (K+L) v))
    (hx : x ∈ F.domain K L u) (hy : y ∈ F.domain K L u)
    (hx' : x ∈ F.domain K L v) (hy' : y ∈ F.domain K L v)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    (F.centered K L u (a • x+b • y)).point v =
      a • (F.centered K L u x).point v + b • (F.centered K L u y).point v := by
  simp only [centered,graphPoint_pair hu hx hy ha hb hab,graphPoint_pair hv hx' hy' ha hb hab]
  module

theorem centered_middle (hu : InjOn F.index (exposed (K+L) u))
    (hv : InjOn F.index (exposed (K+L) v))
    (hx : x ∈ F.domain K L u) (hy : y ∈ F.domain K L u)
    (hx' : x ∈ F.domain K L v) (hy' : y ∈ F.domain K L v) :
    (F.centered K L u (midpoint ℝ x y)).point v =
      midpoint ℝ ((F.centered K L u x).point v) ((F.centered K L u y).point v) := by
  simp only [midpoint_eq_smul_add,invOf_eq_inv,smul_add]
  exact centered_pair hu hv hx hy hx' hy' (by norm_num) (by norm_num) (by norm_num)

namespace Trace

theorem kill {u : U n} (h : F.Trace K L v B) (hx : F.Seen K L v x)
    (hy : F.Seen K L v y) (w : base F.vertical)
    (hw : B x (incline F.vertical (F.direction v) w) = 0) :
    fderiv ℝ (F.centered K L u y).gradient ((F.centered K L u y).point v) w = 0 := by
  have hk : incline F.vertical (F.direction v) w ∈ LinearMap.ker (B x).toLinearMap := hw
  rw [h.joint.ker_eq hx.1 hy.1] at hk
  change B y (incline F.vertical (F.direction v) w) = 0 at hk
  change fderiv ℝ (F.sectionTilt K L u y) (F.graphPoint K L v y - F.graphPoint K L u y) w = 0
  rw [(match_deriv h.inj h.pos hy.1 hy.2).fderiv,← h.eq (x:=y) hy]
  simp [congruence,hk]

theorem matched (h : F.Trace K L v B) {E : Submodule ℝ (base F.vertical)}
    (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (hi : InjOn F.index (exposed (K+L) u)) (hp : 0 < ⟪u.val,F.axis.val⟫)
    (hx : x ∈ F.domain K L u) (hy : y ∈ F.domain K L u)
    (hx' : F.Seen K L v x) (hy' : F.Seen K L v y)
    (hz : F.Seen K L v (midpoint ℝ x y))
    (hd : finrank ℝ (LinearMap.range (B x).toLinearMap) ≤ finrank ℝ E) :
    Contact.Aligned {v} E (F.centered K L u (midpoint ℝ x y)) (F.centered K L u x)
      (F.centered K L u y) := by
  intro w hw
  have : w = v := hw
  subst w
  have hm := (F.convex_domain K L u).midpoint_mem hx hy
  have ht {z} (hu : z ∈ F.domain K L u) (hv : F.Seen K L v z) :=
    (match_graph hs hk hi h.inj hp h.pos hu hv.1).2.2
  let A := (B x).toLinearMap.comp (incline F.vertical (F.direction v)).toLinearMap
  refine ⟨centered_middle hi h.inj hx hy hx'.1 hy'.1,
    (ht hm hz).trans (ht hx hx').symm,(ht hm hz).trans (ht hy hy').symm,
    LinearMap.ker A,?_,h.kill hx' hz,h.kill hx' hx',h.kill hx' hy'⟩
  have he : LinearMap.range A ≤ LinearMap.range (B x).toLinearMap := by
    rintro _ ⟨w,rfl⟩
    exact ⟨incline F.vertical (F.direction v) w,rfl⟩
  exact A.finrank_range_add_finrank_ker.symm.le.trans
    (Nat.add_le_add_right ((Submodule.finrank_mono he).trans hd) _)

end Trace
end Frame
end Dar.Boundary.Chart
