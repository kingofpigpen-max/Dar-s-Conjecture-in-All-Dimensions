module

public import Dar.IntersectionRatio

@[expose] public section

/-!
# A common strict support inequality

Both normals expose the same point of the intersection. The same point
of K witnesses the strict support inequality for both normals. This
also gives a quantitative estimate on their relative displacements.
-/

open MeasureTheory Set ConvexBody Filter Topology Metric
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary.Intersection
open Competitor

variable {n : ℕ} {K L C Y : ConvexBody (E n)} {t r β : ℝ} {x y z o : E n} {u v : U n}

noncomputable def gap (K C : ConvexBody (E n)) (o : E n) (β : ℝ) (u : U n) :=
  h (-o +ᵥ K) u - β*h (-o +ᵥ C) u

theorem continuous_gap (K C : ConvexBody (E n)) (o : E n) (β : ℝ) :
    Continuous (gap K C o β) :=
  (Convex.continuous_innerSupportFun_sphere _).sub
    (continuous_const.mul (Convex.continuous_innerSupportFun_sphere _))

noncomputable def slack (o x y : E n) (β : ℝ) (w : E n) :=
  ⟪y-x,w⟫ - (β-1)*⟪x-o,w⟫

theorem gap_eq (hu : (u,x) ∈ bundle C) (hy : (u,y) ∈ bundle K) :
    gap K C o β u = slack o x y β u.val := by
  unfold gap h slack
  rw [innerSupportFun_vadd,innerSupportFun_vadd,inner_neg_left,
    ← show ⟪x,u.val⟫ = C.innerSupportFun u.val from hu.2,
    ← show ⟪y,u.val⟫ = K.innerSupportFun u.val from hy.2,
    inner_sub_left,inner_sub_left]
  ring

theorem slack_le (hu : (u,x) ∈ bundle C) (hy : y ∈ K) :
    slack o x y β u.val ≤ gap K C o β u := by
  unfold gap h slack
  rw [innerSupportFun_vadd,innerSupportFun_vadd,inner_neg_left,
    ← show ⟪x,u.val⟫ = C.innerSupportFun u.val from hu.2,
    inner_sub_left,inner_sub_left]
  linarith [K.inner_le_innerSupportFun u.val hy]

theorem support_pos (ho : o ∈ interior (C : Set (E n))) (hu : (u,x) ∈ bundle C) :
    0 < ⟪x-o,u.val⟫ := by
  rw [inner_sub_left,show ⟪x,u.val⟫ = h C u from hu.2]
  exact sub_pos.mpr (interior_lt_h ho u)

structure Match (K L C : ConvexBody (E n)) (o : E n) (β : ℝ)
    (u v : U n) (x y : E n) (b : ℝ) : Prop where
  first : (u,x) ∈ bundle C
  second : (v,x) ∈ bundle C
  boundary : (v,x) ∈ bundle L
  witness : (u,y) ∈ bundle K
  pos : 0 < b
  strict : 0 < slack o x y β u.val
  equality : ⟪y-x,u.val⟫ = b * ⟪y-x,v.val⟫
  compare : ∀ z ∈ C, ⟪z-x,u.val⟫ ≤ b * ⟪z-x,v.val⟫

variable {b : ℝ}

theorem Match.less (m : Match K L C o β u v x y b) (ho : o ∈ interior (C : Set (E n)))
    (hβ : 1 ≤ β) : gap K C o β u ≤ b * slack o x y β v.val := by
  have h := m.compare _ (interior_subset ho)
  rw [← neg_sub x o,inner_neg_left,inner_neg_left] at h
  rw [gap_eq m.first m.witness,slack,slack,m.equality]
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hβ)]

theorem Match.strict_second (m : Match K L C o β u v x y b) (ho : o ∈ interior (C : Set (E n)))
    (hβ : 1 ≤ β) : 0 < slack o x y β v.val := by
  have hh := m.less ho hβ
  rw [gap_eq m.first m.witness] at hh
  exact pos_of_mul_pos_right (m.strict.trans_le hh) m.pos.le

theorem Match.gap_le (m : Match K L C o β u v x y b) (ho : o ∈ interior (C : Set (E n)))
    (hβ : 1 ≤ β) : gap K C o β u ≤ b * gap K C o β v :=
  (m.less ho hβ).trans (mul_le_mul_of_nonneg_left (slack_le m.second m.witness.1) m.pos.le)

variable [NeZero n]

theorem exists_match (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (ht : 0 < t) (he : L = Y+t • unitBall n) (ho : o ∈ interior (C : Set (E n)))
    (hβ : 1 ≤ β) (hu : (u,x) ∈ bundle C) (hg : 0 < gap K C o β u) :
    ∃ y b, Match K L C o β u (normal L x) x y b := by
  obtain ⟨y,hy⟩ : ∃ y, (u,y) ∈ bundle K := K.exists_mem_inner_eq_innerSupportFun u.val
  rw [gap_eq hu hy] at hg
  have hpos : 0 < ⟪y-x,u.val⟫ :=
    (mul_nonneg (sub_nonneg.mpr hβ) (support_pos ho hu).le).trans_lt (sub_pos.mp hg)
  have hf := active_second hi hu hy.1 hpos
  have hL := interior_mono (show (C : Set (E n)) ⊆ L from hi.subset.trans inter_subset_right) ho
  have hv := mem_bundle_iff.mpr (normal_spec ⟨o,hL⟩ hf)
  have hC : (normal L x,x) ∈ bundle C := by
    refine ⟨hu.1,le_antisymm (C.inner_le_innerSupportFun _ hu.1) ?_⟩
    change h C (normal L x) ≤ ⟪x,(normal L x).val⟫
    rw [show ⟪x,(normal L x).val⟫ = h L (normal L x) from hv.2]
    exact le_iff_forall_innerSupportFun_sphere_le.mp
      (show C ≤ L from hi.subset.trans inter_subset_right) _
  obtain ⟨hp,hq⟩ := ratio hi ht he ho hu hv hy.1 hpos
  exact ⟨y,_,hu,hC,hv,hy,div_pos hpos hp,hg,(div_mul_cancel₀ _ hp.ne').symm,hq⟩

end Dar.Boundary.Intersection
