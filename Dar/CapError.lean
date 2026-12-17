module

public import Dar.PureCut

@[expose] public section

/-!
# The error of an arbitrary cut

For a minimizing pair, the contributions of the two pieces sum to at least one.
The excess is bounded by the first moment of the inherited measure tested
against the difference of the two maximizing translations.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Cut
open Competitor Dar.Dual

variable {n : ℕ} {K L C : ConvexBody (E n)} {P : Bodies n} {w : ℝ}
variable {μ ν : Measure (U n)} {u : U n} {p : Ioo (0 : ℝ) 1}
variable {pos : Position P K L C}

/-- Signed error in the two translations, before division by the dimension. -/
noncomputable def capError (μ : Measure (U n)) (A : CutPiece pos u p)
    (B : CutPiece pos (-u) (other p)) : ℝ :=
  -⟪V ⟨0,pos.inside⟩ μ u p, A.z - B.z⟫

/-- Translation of a support test with a possibly unbalanced measure. -/
theorem translated_pair (σ : Measure (U n)) [IsFiniteMeasure σ] (z : E n)
    (Y : ConvexBody (E n)) :
    pair σ (z +ᵥ Y) = pair σ Y + ⟪(∫ v : U n, v.val ∂σ), z⟫ / (n:ℝ) := by
  have hi : Integrable (fun v : U n => v.val) σ :=
    continuous_subtype_val.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hp : Integrable (h Y) σ :=
    (Convex.continuous_innerSupportFun_sphere Y).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  have he : h (z +ᵥ Y) = fun v => ⟪z,v.val⟫ + h Y v :=
    funext fun v => innerSupportFun_vadd _ _ _
  unfold pair
  rw [he,integral_add (hi.const_inner z) hp,integral_inner hi,real_inner_comm z]
  ring

/-- The new face belongs to the second measure, whose moment is opposite
to that of the first. -/
theorem augmented_moment (hC : (interior (C : Set (E n))).Nonempty)
    (u : U n) (p : Ioo (0 : ℝ) 1) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hs : areaMeasure (n-1) C = μ + ν) :
    (∫ v : U n, v.val ∂augmented hC ν u p) = -V hC μ u p := by
  have he := cap_split hC u p hs
  have hi : Integrable (fun v : U n => v.val) (areaMeasure (n-1) (capBody hC u p)) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hv := integral_coe_areaMeasure_eq_zero (n-1) (capBody hC u p)
  rw [he] at hi hv
  rw [integral_add_measure hi.left_of_add_measure hi.right_of_add_measure,add_comm] at hv
  exact eq_neg_of_add_eq_zero_left hv

/-- Minkowski's first inequality on a single cap, keeping the translation term. -/
theorem contribution_translated_le (hn : 2 ≤ n) (hc : Contacts K L C μ ν)
    (hc' : Contacts L K C ν μ) (A : CutPiece pos u p) :
    contribution p.val A.Q ≤ expense A μ ν - ⟪V ⟨0,pos.inside⟩ μ u p,A.z⟫ / (n:ℝ) := by
  have hn' : 0 < n := by omega
  have := hc.finite
  have := hc'.finite
  have hC : (interior (C : Set (E n))).Nonempty := ⟨0,pos.inside⟩
  have hs := cap_split hC u p (split_area hn' hc)
  have : IsFiniteMeasure (inherited hC μ u p) :=
    isFiniteMeasure_of_le (areaMeasure (n-1) (capBody hC u p))
      ((Measure.le_add_right le_rfl).trans_eq hs.symm)
  have : IsFiniteMeasure (augmented hC ν u p) :=
    isFiniteMeasure_of_le (areaMeasure (n-1) (capBody hC u p))
      ((Measure.le_add_left le_rfl).trans_eq hs.symm)
  have hm := (first_comparison hn (interior_capBody hC u p) A.inside).1
  rw [hs,Dual.pair_add] at hm
  have hx := (pair_of_subset hn' (inherited hC μ u p)
    (A.inter.subset.trans inter_subset_left)).1
  have hy := (pair_of_subset hn' (augmented hC ν u p)
    (show (A.Z : Set (E n)) ⊆ (↑(A.z +ᵥ A.Y) : Set (E n)) from
      A.inter.subset.trans inter_subset_right)).1
  rw [contribution_eq hn']
  refine (hm.trans (add_le_add hx hy)).trans_eq ?_
  rw [translated_pair,augmented_moment hC u p (split_area hn' hc),inner_neg_left,
    neg_div,← add_assoc,← sub_eq_add_neg]
  rfl

/-- A strict deficit would force equality by the scalar rigidity theorem. -/
theorem contribution_lower (hn : 0 < n) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w n P) (A : CutPiece pos u p)
    (B : CutPiece pos (-u) (other p)) :
    1 ≤ contribution p.val A.Q + contribution (other p).val B.Q := by
  by_contra! hlt
  have ha := p.property.1
  have hb := (other p).property.1
  have hsum : p.val + (other p).val = 1 := by simp [other]
  obtain ⟨hA,hB⟩ := equality hn hw hw' hp A.Q B.Q ha hb hsum A.prod B.prod (A.sum_le B) hlt.le
  unfold contribution at hlt
  rw [hA.1,hB.1,div_self ha.ne',div_self hb.ne',Real.one_rpow,mul_one,mul_one,hsum] at hlt
  exact lt_irrefl _ hlt

/-- The two-sided cap estimate for arbitrary maximizing translations. -/
theorem cap_error (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w n P) (hc : Contacts K L C μ ν)
    (hc' : Contacts L K C ν μ) (A : CutPiece pos u p) (B : CutPiece pos (-u) (other p)) :
    1 ≤ contribution p.val A.Q + contribution (other p).val B.Q ∧
      contribution p.val A.Q + contribution (other p).val B.Q ≤ 1 + capError μ A B / (n:ℝ) := by
  have hn' : 0 < n := by omega
  have := hc.finite
  have hC : (interior (C : Set (E n))).Nonempty := ⟨0,pos.inside⟩
  have hμ : μ ≤ areaMeasure (n-1) C :=
    (Measure.le_add_right le_rfl).trans_eq (split_area hn' hc).symm
  have hA := contribution_translated_le hn hc hc' A
  have hB := contribution_translated_le hn hc hc' B
  rw [V_neg hC u p hμ hc'.balance,inner_neg_left,neg_div] at hB
  refine ⟨contribution_lower hn' hw hw' hp A B,(add_le_add hA hB).trans ?_⟩
  rw [capError,inner_sub_right,neg_div,sub_div]
  linarith only [expense_le hn' hc hc' A B]

theorem capError_nonneg (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w n P) (hc : Contacts K L C μ ν)
    (hc' : Contacts L K C ν μ) (A : CutPiece pos u p) (B : CutPiece pos (-u) (other p)) :
    0 ≤ capError μ A B := by
  have he := cap_error hn hw hw' hp hc hc' A B
  have hd : 0 ≤ capError μ A B / (n:ℝ) := by linarith only [he.1.trans he.2]
  rwa [le_div_iff₀ (show 0 < (n:ℝ) by positivity),zero_mul] at hd

end Dar.Cut
