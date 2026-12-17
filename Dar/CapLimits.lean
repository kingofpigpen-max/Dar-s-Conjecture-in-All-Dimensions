module

public import Dar.CapError

@[expose] public section

/-!
# Nearly balanced caps

The logarithmic tangent inequality controls the squared deviations of
the square roots of the two volume ratios. Thus a translation error of
smaller order than the cap fraction forces both ratios to approach one.
The same error controls the loss in the two support comparisons.
-/

open MeasureTheory Set ConvexBody Filter
open scoped Pointwise RealInnerProductSpace Topology

namespace Dar.Cut
open Competitor Dar.Dual

variable {ι : Type*} {l : Filter ι}

private theorem sqrt_gap {x : ℝ} (hx : 0 < x) :
    (√x - 1)^2 ≤ x - 1 - Real.log x := by
  have he := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hx)
  rw [Real.log_sqrt hx.le] at he
  linarith only [he,Real.sq_sqrt hx.le]

private theorem tangent {x y δ : ℝ} (hx : 0 < x) (hy : 0 < y) (hδ : 0 < δ)
    (h : 1 ≤ x * y ^ δ) :
    (√x - 1)^2 + δ * (√y - 1)^2 ≤ x - 1 + δ * (y - 1) := by
  have hl := Real.log_nonneg h
  rw [Real.log_mul hx.ne' (Real.rpow_pos_of_pos hy δ).ne',Real.log_rpow hy] at hl
  linarith only [sqrt_gap hx,mul_le_mul_of_nonneg_left (sqrt_gap hy) hδ.le,hl]

private theorem sqrt_squeeze {x e : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    (h : ∀ i, (√(x i) - 1)^2 ≤ e i) (he : Tendsto e l (𝓝 0)) :
    Tendsto x l (𝓝 1) := by
  have hs : Tendsto (fun i => √(x i)) l (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_)
      (show Tendsto (fun i => √(e i)) l (𝓝 0) by simpa using he.sqrt)
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (h i)
  simpa only [Real.sq_sqrt (hx _),one_pow] using hs.pow 2

variable {n : ℕ} {K L C : ConvexBody (E n)} {P : Bodies n} {w : ℝ}
variable {μ ν : Measure (U n)} {u : U n} {p : Ioo (0 : ℝ) 1}
variable {pos : Position P K L C}

/-- The sum ratio uses ordinary volumes, so the coefficient of the
overlap radius is n times the exponent in the quotient. -/
theorem cap_bound (hn : 0 < n) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w n P) (A : CutPiece pos u p) :
    1 ≤ A.Q.volumes.sumVol / (p.val * P.volumes.sumVol) *
      ((A.Q.M / p.val) ^ (n:ℝ)⁻¹) ^ ((n:ℝ) * (2*w-1)) := by
  have hm := div_pos A.Q.posM p.property.1
  rw [Real.rpow_natCast_mul (Real.rpow_nonneg hm.le _),
    Real.rpow_inv_natCast_pow hm.le hn.ne']
  exact Division.normalized_bound hn hw hw' hp A.Q p.property.1 A.prod

private theorem cap_tangent (hn : 0 < n) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w n P) (A : CutPiece pos u p) :
    (√(A.Q.volumes.sumVol / (p.val * P.volumes.sumVol)) - 1)^2 +
      (n:ℝ) * (2*w-1) * (√((A.Q.M / p.val) ^ (n:ℝ)⁻¹) - 1)^2 ≤
      A.Q.volumes.sumVol / (p.val * P.volumes.sumVol) - 1 +
      (n:ℝ) * (2*w-1) * ((A.Q.M / p.val) ^ (n:ℝ)⁻¹ - 1) :=
  tangent (div_pos A.Q.volumes.sum_pos (mul_pos p.property.1 P.volumes.sum_pos))
    (Real.rpow_pos_of_pos (div_pos A.Q.posM p.property.1) _)
    (mul_pos (Nat.cast_pos.mpr hn) (by linarith)) (cap_bound hn hw hw' hp A)

/-- Quantitative rigidity on the first of the two pieces. -/
theorem cap_control (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w n P) (hc : Contacts K L C μ ν)
    (hc' : Contacts L K C ν μ) (A : CutPiece pos u p) (B : CutPiece pos (-u) (other p)) :
    (√(A.Q.volumes.sumVol / (p.val * P.volumes.sumVol)) - 1)^2 +
      (n:ℝ) * (2*w-1) * (√((A.Q.M / p.val) ^ (n:ℝ)⁻¹) - 1)^2 ≤
      (n:ℝ) * (2*w-1) * (capError μ A B / p.val / (n:ℝ)) := by
  have hn' : 0 < n := by omega
  have hδ : 0 < (n:ℝ) * (2*w-1) := mul_pos (Nat.cast_pos.mpr hn') (by linarith)
  have hA := cap_tangent hn' hw hw' hp A
  have hB := cap_tangent hn' hw hw' hp B
  have hB' := (add_nonneg (sq_nonneg _) (mul_nonneg hδ.le (sq_nonneg _))).trans hB
  have he := (cap_error hn hw hw' hp hc hc' A B).2
  unfold contribution at he
  have hs : p.val * (A.Q.volumes.sumVol / (p.val * P.volumes.sumVol)) +
      (other p).val * (B.Q.volumes.sumVol / ((other p).val * P.volumes.sumVol)) ≤ 1 := by
    rw [← mul_div_assoc,← mul_div_assoc,mul_div_mul_left _ _ p.property.1.ne',
      mul_div_mul_left _ _ (other p).property.1.ne',← add_div]
    exact (div_le_one P.volumes.sum_pos).mpr (A.sum_le B)
  have ht : p.val + (other p).val = 1 := by simp [other]
  refine hA.trans ?_
  apply le_of_mul_le_mul_left _ p.property.1
  rw [mul_left_comm p.val,← mul_div_assoc p.val (capError μ A B / p.val),
    mul_div_cancel₀ _ p.property.1.ne']
  linarith only [hs,ht,mul_le_mul_of_nonneg_left he hδ.le,
    mul_le_mul_of_nonneg_left hB' (other p).property.1.le,
    congrArg (fun x => (n:ℝ) * (2*w-1) * x) ht]

/-- Support tests of both summands in maximizing position. -/
noncomputable def capSupport (μ ν : Measure (U n)) (A : CutPiece pos u p) : ℝ :=
  pair (inherited ⟨0,pos.inside⟩ μ u p) A.X +
    pair (augmented ⟨0,pos.inside⟩ ν u p) (A.z +ᵥ A.Y)

/-- The first mixed volume of the original cap with the maximizing intersection. -/
noncomputable def capMixed (A : CutPiece pos u p) : ℝ :=
  pair (areaMeasure (n-1) (capBody ⟨0,pos.inside⟩ u p)) A.Z

theorem capSupport_eq (hn : 0 < n) (hc : Contacts K L C μ ν)
    (hc' : Contacts L K C ν μ) (A : CutPiece pos u p) :
    capSupport μ ν A = expense A μ ν - ⟪V ⟨0,pos.inside⟩ μ u p,A.z⟫ / (n:ℝ) := by
  have := hc.finite
  have := hc'.finite
  have hC : (interior (C : Set (E n))).Nonempty := ⟨0,pos.inside⟩
  have hs := cap_split hC u p (split_area hn hc)
  have : IsFiniteMeasure (augmented hC ν u p) :=
    isFiniteMeasure_of_le (areaMeasure (n-1) (capBody hC u p))
      ((Measure.le_add_left le_rfl).trans_eq hs.symm)
  rw [capSupport,translated_pair,augmented_moment hC u p (split_area hn hc),
    inner_neg_left,neg_div,← add_assoc,← sub_eq_add_neg]
  rfl

theorem cap_mixed_le (hn : 2 ≤ n) (hc : Contacts K L C μ ν)
    (hc' : Contacts L K C ν μ) (A : CutPiece pos u p) :
    contribution p.val A.Q ≤ capMixed A ∧ capMixed A ≤ capSupport μ ν A := by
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
  rw [contribution_eq hn']
  refine ⟨(first_comparison hn (interior_capBody hC u p) A.inside).1,?_⟩
  rw [capMixed,hs,Dual.pair_add]
  exact add_le_add (pair_of_subset hn' (inherited hC μ u p)
    (A.inter.subset.trans inter_subset_left)).1 (pair_of_subset hn' (augmented hC ν u p)
      (show (A.Z : Set (E n)) ⊆ (↑(A.z +ᵥ A.Y) : Set (E n)) from
        A.inter.subset.trans inter_subset_right)).1

theorem cap_support_le (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w n P) (hc : Contacts K L C μ ν)
    (hc' : Contacts L K C ν μ) (A : CutPiece pos u p) (B : CutPiece pos (-u) (other p)) :
    capSupport μ ν A ≤ contribution p.val A.Q + capError μ A B / (n:ℝ) := by
  have hn' : 0 < n := by omega
  have := hc.finite
  have hC : (interior (C : Set (E n))).Nonempty := ⟨0,pos.inside⟩
  have hμ : μ ≤ areaMeasure (n-1) C :=
    (Measure.le_add_right le_rfl).trans_eq (split_area hn' hc).symm
  have hB := contribution_translated_le hn hc hc' B
  rw [V_neg hC u p hμ hc'.balance,inner_neg_left,neg_div] at hB
  rw [capSupport_eq hn' hc hc',capError,inner_sub_right,neg_div,sub_div]
  linarith only [expense_le hn' hc hc' A B,hB,contribution_lower hn' hw hw' hp A B]

variable {u : ι → U n} {p : ι → Ioo (0 : ℝ) 1}

/-- All limits are normalized by the prescribed volume fraction.
The cut direction may vary with the index. -/
structure CapLimits (μ ν : Measure (U n)) (A : ∀ i, CutPiece pos (u i) (p i))
    (l : Filter ι) : Prop where
  radius : Tendsto (fun i => ((A i).Q.M / (p i).val) ^ (n:ℝ)⁻¹) l (𝓝 1)
  overlap : Tendsto (fun i => (A i).Q.M / (p i).val) l (𝓝 1)
  sum : Tendsto (fun i => (A i).Q.volumes.sumVol / (p i).val) l (𝓝 P.volumes.sumVol)
  support : Tendsto (fun i => capSupport μ ν (A i) / (p i).val) l (𝓝 1)
  mixed : Tendsto (fun i => capMixed (A i) / (p i).val) l (𝓝 1)

/-- A translation error of smaller order than the cap fraction gives
the limiting volume ratios and both limiting support tests. -/
theorem cap_limits (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w n P) (hc : Contacts K L C μ ν)
    (hc' : Contacts L K C ν μ) (A : ∀ i, CutPiece pos (u i) (p i))
    (B : ∀ i, CutPiece pos (-(u i)) (other (p i)))
    (hΔ : Tendsto (fun i => capError μ (A i) (B i) / (p i).val) l (𝓝 0)) :
    CapLimits μ ν A l := by
  have hn' : 0 < n := by omega
  have hδ : 0 < (n:ℝ) * (2*w-1) := mul_pos (Nat.cast_pos.mpr hn') (by linarith)
  have he := hΔ.div_const (n:ℝ)
  rw [zero_div] at he
  have hb (i : ι) := cap_control hn hw hw' hp hc hc' (A i) (B i)
  have hr : Tendsto (fun i => ((A i).Q.M / (p i).val) ^ (n:ℝ)⁻¹) l (𝓝 1) := by
    refine sqrt_squeeze (fun i => Real.rpow_nonneg (div_pos (A i).Q.posM (p i).property.1).le _)
      (fun i => le_of_mul_le_mul_left ?_ hδ) he
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (hb i)
  have hd : Tendsto (fun i => (A i).Q.volumes.sumVol / ((p i).val * P.volumes.sumVol))
      l (𝓝 1) := by
    have hx := he.const_mul ((n:ℝ) * (2*w-1))
    rw [mul_zero] at hx
    refine sqrt_squeeze (fun i => (div_pos (A i).Q.volumes.sum_pos
      (mul_pos (p i).property.1 P.volumes.sum_pos)).le) (fun i => ?_) hx
    exact (le_add_of_nonneg_right (mul_nonneg hδ.le (sq_nonneg _))).trans (hb i)
  have ht (i : ι) := cap_mixed_le hn hc hc' (A i)
  have hlow (i : ι) : ((A i).Q.M / (p i).val) ^ (n:ℝ)⁻¹ ≤ capMixed (A i) / (p i).val := by
    rw [le_div_iff₀ (p i).property.1,mul_comm]
    exact (ht i).1
  have hmid (i : ι) : capMixed (A i) / (p i).val ≤ capSupport μ ν (A i) / (p i).val :=
    div_le_div_of_nonneg_right (ht i).2 (p i).property.1.le
  have hu : Tendsto (fun i => capSupport μ ν (A i) / (p i).val) l (𝓝 1) := by
    have hwk := hr.add he
    rw [add_zero] at hwk
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hr hwk
      (fun i => (hlow i).trans (hmid i)) (fun i => ?_)
    have hi := div_le_div_of_nonneg_right
      (cap_support_le hn hw hw' hp hc hc' (A i) (B i)) (p i).property.1.le
    rwa [add_div,contribution,mul_div_cancel_left₀ _ (p i).property.1.ne',
      div_right_comm (capError μ (A i) (B i))] at hi
  refine ⟨hr,?_,?_,hu,tendsto_of_tendsto_of_tendsto_of_le_of_le hr hu hlow hmid⟩
  · have hm := hr.pow n
    rw [one_pow] at hm
    exact hm.congr' (Eventually.of_forall fun i =>
      Real.rpow_inv_natCast_pow (div_pos (A i).Q.posM (p i).property.1).le hn'.ne')
  · have hs := hd.mul_const P.volumes.sumVol
    rw [one_mul] at hs
    refine hs.congr' (Eventually.of_forall fun i => ?_)
    rw [div_mul_eq_mul_div,mul_div_mul_right _ _ P.volumes.sum_pos.ne']

end Dar.Cut
