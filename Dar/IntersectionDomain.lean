module

public import Dar.IntersectionLimit

@[expose] public section

/-!
# Raising the level before taking parallel bodies

For two distinct levels the closed higher level lies in the open
lower level. Both the normal to the parallel body and its transfer
lie in the higher level whenever the first normal does.
-/

open MeasureTheory Set ConvexBody Filter Topology Metric
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary.Intersection
open Competitor

variable {n : ℕ} {K L C Y : ConvexBody (E n)} {t r β : ℝ} {x y z o : E n} {u v : U n}

open TopologicalSpace

variable {a : ℝ}

def domain (K C : ConvexBody (E n)) (o : E n) (β : ℝ) : Opens (U n) :=
  ⟨{u | 0 < gap K C o β u},isOpen_lt continuous_const (continuous_gap K C o β)⟩

def band (K C : ConvexBody (E n)) (o : E n) (a : ℝ) :=
  {u | 0 ≤ gap K C o a u}

theorem compact_band (K C : ConvexBody (E n)) (o : E n) (a : ℝ) :
    IsCompact (band K C o a) :=
  (isClosed_le continuous_const (continuous_gap K C o a)).isCompact

theorem gap_decreases (ho : o ∈ interior (C : Set (E n))) (ha : β < a) (u : U n) :
    gap K C o a u < gap K C o β u := by
  unfold gap
  apply sub_lt_sub_left
  apply mul_lt_mul_of_pos_right ha
  unfold h
  rw [innerSupportFun_vadd,inner_neg_left]
  linarith [show ⟪o,u.val⟫ < C.innerSupportFun u.val from interior_lt_h ho u]

theorem band_subset (ho : o ∈ interior (C : Set (E n))) (ha : β < a) :
    band K C o a ⊆ domain K C o β :=
  fun u hu => lt_of_le_of_lt hu (gap_decreases ho ha u)

theorem domain_band : (domain K C o a : Set (U n)) ⊆ band K C o a :=
  fun u hu => (show 0 < gap K C o a u from hu).le

theorem domain_le (ho : o ∈ interior (C : Set (E n))) (ha : β < a) :
    domain K C o a ≤ domain K C o β :=
  domain_band.trans (band_subset ho ha)

variable [NeZero n]

noncomputable def imageNormal (C L : ConvexBody (E n)) (z : E n) :=
  normal L (nearest C z)

theorem image_domain (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (ht : 0 < t) (he : L = Y+t • unitBall n) (ho : o ∈ interior (C : Set (E n)))
    (ha : 1 ≤ a) (hr : 0 < r) (hz : (u,z) ∈ bundle (C+r • unitBall n))
    (hu : u ∈ domain K C o a) :
    imageNormal C L z ∈ domain K C o a ∧
    (imageNormal C L z).val = transfer C Y t z ∧
      ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → 0 < p+q →
        ∃ w ∈ domain K C o a, ∃ c : ℝ, 0 < c ∧ p • u.val + q • transfer C Y t z = c • w.val := by
  obtain ⟨ez,hx⟩ := parallel_point hr.le hz
  obtain ⟨y,b,m⟩ := exists_match hi ht he ho ha hx hu
  have hh : transfer C Y t z = (imageNormal C L z).val :=
    (congrArg (transfer C Y t) ez).trans (m.transfer_eq ht he hr.le)
  refine ⟨lt_of_lt_of_le (m.strict_second ho ha) (slack_le m.second m.witness.1),hh.symm,?_⟩
  rw [hh]
  exact m.join ho ha

theorem image_sector (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (ht : 0 < t) (he : L = Y+t • unitBall n) (hC : (interior (C : Set (E n))).Nonempty)
    (hr : 0 < r) (hz : (u,z) ∈ bundle (C+r • unitBall n))
    (hu : u ∈ sectorL K L C) : imageNormal C L z = u :=
  normal_eq_of_bundle (hC.mono (interior_mono (hi.subset.trans inter_subset_right))) ⟨t,Y,ht,he⟩
    (sector_bundle hi hu (parallel_point hr.le hz).2)

end Dar.Boundary.Intersection
