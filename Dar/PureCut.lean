module

public import Dar.CapMap
public import Dar.CutPairs
public import Dar.CutEquality
public import Dar.PureComparison

@[expose] public section

/-!
# Cutting a minimizing pair at a zero of the cap map

The contributions of the two new faces cancel, even when the cut of
the second summand occurs at a different height from that of the
overlap. Equality in the scalar argument then forces equality in the
mixed volume comparison on each side.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Cut
open Competitor Dar.Dual

variable {n : ℕ} {K L C : ConvexBody (E n)} {P : Bodies n} {w : ℝ}
variable {μ ν : Measure (U n)} {u : U n} {p : Ioo (0 : ℝ) 1}

private theorem share_total (hn : 0 < n) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hc : Contacts K L C μ ν) : pair μ K + pair ν L = 1 := by
  have he := pair_self hn hc.inside
  rw [hc.unit,hc.split,Dual.pair_add] at he
  unfold pair at he
  rw [integral_congr_ae hc.left,integral_congr_ae hc.right] at he
  exact he

private theorem support_le (hn : 0 < n)
    (hC : (interior (C : Set (E n))).Nonempty)
    (hK : (interior (K : Set (E n))).Nonempty)
    (μ : Measure (U n)) [IsFiniteMeasure μ] (hμ : μ ≤ areaMeasure (n-1) C)
    (u : U n) (p : Ioo (0 : ℝ) 1) :
    pair (inherited hC μ u p) (capBody hK u p) +
    pair (inherited hC μ (-u) (other p)) (capBody hK (-u) (other p)) ≤ pair μ K := by
  have := isFiniteMeasure_of_le μ (inherited_le hC u p hμ)
  have := isFiniteMeasure_of_le μ (inherited_le hC (-u) (other p) hμ)
  have sub (v : U n) (q : Ioo (0 : ℝ) 1) : (capBody hK v q : Set (E n)) ⊆ K :=
    fun _ hx => hx.1
  exact (add_le_add (pair_of_subset hn _ (sub u p)).1
    (pair_of_subset hn _ (sub (-u) (other p))).1).trans_eq
    ((Dual.pair_add _ _ _).symm.trans (congrArg (fun σ => pair σ K) (inherited_add hC u p hμ)))

private theorem face_pair (hC : (interior (C : Set (E n))).Nonempty)
    (hL : (interior (L : Set (E n))).Nonempty) (u : U n) (p : Ioo (0 : ℝ) 1) :
    pair (face hC u p) (capBody hL u p) =
      (n:ℝ)⁻¹ * ((areaMeasure (n-1) (capBody hC u p) {-u}).toReal * -capHeight hL u p) := by
  unfold pair face
  rw [integral_smul_measure,integral_dirac,smul_eq_mul,h_capBody_neg]

private theorem face_finite (hC : (interior (C : Set (E n))).Nonempty)
    (u : U n) (p : Ioo (0 : ℝ) 1) : IsFiniteMeasure (face hC u p) :=
  isFiniteMeasure_of_le (areaMeasure (n-1) (capBody hC u p))
    ((Measure.le_add_left le_rfl).trans_eq (old_add_new _ _))

private theorem augmented_le (hn : 0 < n)
    (hC : (interior (C : Set (E n))).Nonempty)
    (hL : (interior (L : Set (E n))).Nonempty)
    (ν : Measure (U n)) [IsFiniteMeasure ν] (hν : ν ≤ areaMeasure (n-1) C)
    (u : U n) (p : Ioo (0 : ℝ) 1) :
    pair (augmented hC ν u p) (capBody hL u p) +
    pair (augmented hC ν (-u) (other p)) (capBody hL (-u) (other p)) ≤ pair ν L := by
  have := isFiniteMeasure_of_le ν (inherited_le hC u p hν)
  have := isFiniteMeasure_of_le ν (inherited_le hC (-u) (other p) hν)
  have := face_finite hC u p
  have := face_finite hC (-u) (other p)
  unfold augmented
  rw [Dual.pair_add,Dual.pair_add,add_add_add_comm,face_pair,face_pair]
  refine (add_le_of_nonpos_right ?_).trans (support_le hn hC hL ν hν u p)
  unfold other
  rw [neg_neg,capHeight_neg,(old_cap hC u p).2.2.2.1]
  exact le_of_eq (by ring)

variable {pos : Position P K L C}

theorem contribution_eq (hn : 0 < n) (A : CutPiece pos u p) :
    contribution p.val A.Q =
      size A.Z * size (capBody ⟨0,pos.inside⟩ u p) ^ (n-1) := by
  have hp := p.property.1
  unfold contribution size
  erw [volume_capBody,pos.unit,mul_one,A.volume,Real.div_rpow A.Q.posM.le hp.le,
    ← mul_div_assoc,div_eq_iff (Real.rpow_pos_of_pos hp _).ne',mul_assoc,← pow_succ,
    Nat.sub_add_cancel hn,Real.rpow_inv_natCast_pow hp.le hn.ne',mul_comm]

theorem split_area (hn : 0 < n) (hc : Contacts K L C μ ν) :
    areaMeasure (n-1) C = μ + ν := by
  rw [← hc.split,area,Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure hn C hc.inside]

noncomputable def expense (A : CutPiece pos u p) (μ ν : Measure (U n)) :=
  pair (inherited ⟨0,pos.inside⟩ μ u p) A.X +
    pair (augmented ⟨0,pos.inside⟩ ν u p) A.Y

theorem expense_le (hn : 0 < n) (hc : Contacts K L C μ ν)
    (hc' : Contacts L K C ν μ) (A : CutPiece pos u p) (B : CutPiece pos (-u) (other p)) :
    expense A μ ν + expense B μ ν ≤ 1 := by
  have := hc.finite
  have := hc'.finite
  have hC : (interior (C : Set (E n))).Nonempty := ⟨0,pos.inside⟩
  have hs := split_area hn hc
  have hμ : μ ≤ areaMeasure (n-1) C := (Measure.le_add_right le_rfl).trans_eq hs.symm
  have hν : ν ≤ areaMeasure (n-1) C := (Measure.le_add_left le_rfl).trans_eq hs.symm
  unfold expense
  rw [A.left,A.right,B.left,B.right,add_add_add_comm]
  exact (add_le_add (support_le hn hC pos.left_nonempty μ hμ u p)
    (augmented_le hn hC pos.right_nonempty ν hν u p)).trans_eq (share_total hn hc)

private theorem contribution_le (hn : 2 ≤ n) (hc : Contacts K L C μ ν)
    (hc' : Contacts L K C ν μ) (A : CutPiece pos u p)
    (hz : V ⟨0,pos.inside⟩ μ u p = 0) : contribution p.val A.Q ≤ expense A μ ν := by
  have := hc.finite
  have := hc'.finite
  have hC : (interior (C : Set (E n))).Nonempty := ⟨0,pos.inside⟩
  have hs := split_area (by omega) hc
  rw [contribution_eq (by omega)]
  exact (pure_comparison hn (interior_capBody hC u p) (cap_split hC u p hs)
    (balanced hC u p hs hz) A.inter A.inside).1


/-- All the information retained on a piece after a pure cut. -/
structure OptimalPiece (w : ℝ) (A : CutPiece pos u p) (μ ν : Measure (U n)) : Prop where
  overlap : A.Q.M = p.val
  sum : A.Q.volumes.sumVol = p.val * P.volumes.sumVol
  value : (model.data w).D n = A.Q.volumes.quotient w n
  shape : ∃ a : E n, A.Z = a +ᵥ capBody ⟨0,pos.inside⟩ u p
  split : areaMeasure (n-1) A.Z = inherited ⟨0,pos.inside⟩ μ u p + augmented ⟨0,pos.inside⟩ ν u p
  left : ∀ᵐ v ∂inherited ⟨0,pos.inside⟩ μ u p, h A.Z v = h A.X v
  right : ∀ᵐ v ∂augmented ⟨0,pos.inside⟩ ν u p, h A.Z v = h (A.z +ᵥ A.Y) v
  first : (∫ v : U n, v.val ∂inherited ⟨0,pos.inside⟩ μ u p) = 0
  second : (∫ v : U n, v.val ∂augmented ⟨0,pos.inside⟩ ν u p) = 0

private theorem optimal (hn : 2 ≤ n) (hc : Contacts K L C μ ν)
    (hc' : Contacts L K C ν μ) (A : CutPiece pos u p)
    (hz : V ⟨0,pos.inside⟩ μ u p = 0)
    (he : A.Q.M = p.val ∧ A.Q.volumes.sumVol = p.val * P.volumes.sumVol ∧
      (model.data w).D n = A.Q.volumes.quotient w n)
    (hq : contribution p.val A.Q = expense A μ ν) : OptimalPiece w A μ ν := by
  have := hc.finite
  have := hc'.finite
  have hC : (interior (C : Set (E n))).Nonempty := ⟨0,pos.inside⟩
  have hs := split_area (by omega) hc
  have ht := balanced hC u p hs hz
  have hi := cap_split hC u p hs
  rw [contribution_eq (by omega)] at hq
  have hv : volume.real (A.Z : Set (E n)) = volume.real (capBody hC u p : Set (E n)) := by
    rw [A.volume,he.1,volume_capBody,pos.unit,mul_one]
  obtain ⟨ha,hl,hr⟩ := pure_comparison_eq hn (interior_capBody hC u p) hi ht A.inter A.inside hv hq
  refine ⟨he.1,he.2.1,he.2.2,ha,?_,hl,hr,hz,ht⟩
  obtain ⟨a,ha⟩ := ha
  rw [ha,areaMeasure_vadd]
  exact hi

private theorem contribution_of_overlap (Q : Bodies n) (p : Ioo (0 : ℝ) 1)
    (h : Q.M = p.val) : contribution p.val Q = p.val := by
  rw [contribution,h,div_self p.property.1.ne',Real.one_rpow,mul_one]

/-- Every zero of the cap map produces two minimizing pairs. Their
maximizing intersections are translates of the corresponding pieces
of the original intersection. -/
theorem pure_cut (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w n P) (hc : Contacts K L C μ ν)
    (hc' : Contacts L K C ν μ) (A : CutPiece pos u p) (B : CutPiece pos (-u) (other p))
    (hz : V ⟨0,pos.inside⟩ μ u p = 0) : OptimalPiece w A μ ν ∧ OptimalPiece w B μ ν := by
  have := hc.finite
  have hC : (interior (C : Set (E n))).Nonempty := ⟨0,pos.inside⟩
  have hμ : μ ≤ areaMeasure (n-1) C :=
    (Measure.le_add_right le_rfl).trans_eq (split_area (by omega) hc).symm
  have hz' := V_neg hC u p hμ hc'.balance
  rw [hz,neg_zero] at hz'
  have hA := contribution_le hn hc hc' A hz
  have hB := contribution_le hn hc hc' B hz'
  have hu := expense_le (by omega) hc hc' A B
  have hsum : p.val + (other p).val = 1 := by simp [other]
  obtain ⟨ha,hb⟩ := equality (by omega) hw hw' hp A.Q B.Q p.property.1
    (other p).property.1 hsum A.prod B.prod (A.sum_le B) ((add_le_add hA hB).trans hu)
  have he : contribution p.val A.Q + contribution (other p).val B.Q = 1 := by
    rw [contribution_of_overlap _ _ ha.1,contribution_of_overlap _ _ hb.1,hsum]
  exact ⟨optimal hn hc hc' A hz ha (by linarith only [hA,hB,hu,he]),
    optimal hn hc hc' B hz' hb (by linarith only [hA,hB,hu,he])⟩

end Dar.Cut
