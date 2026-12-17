module

public import Dar.MeanWidth
public import Dar.NormalizePiece
public import Dar.ScaleContacts
public import Dar.SelectionRank

@[expose] public section

/-!
# A selection by integrated widths

A cylinder bound on the first contact measure replaces normalization
by its zonoid. The bound splits exactly on two complementary pieces.
On renormalizing a piece, one inverse dilation of the linear map
restores its image and a second scalar restores the cylinder bound.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Selection
open Competitor Dar.Cut

variable {n r : ℕ} {K L C : ConvexBody (E n)} {P : Bodies n} {w t c : ℝ}
variable {μ ν : Measure (U n)} {u : U n} {p : Ioo (0 : ℝ) 1} {pos : Position P K L C}
variable {T : E n →L[ℝ] E r}

noncomputable def widthSum (T : E n →L[ℝ] E r) (K L C : ConvexBody (E n)) :=
  W T K + W T L + W T C

/-- Minimality among all admissible maps to the same target space.
No frame is fixed in the domain. -/
structure Selected (w : ℝ) (P : Bodies n) (K L C : ConvexBody (E n))
    (T : E n →L[ℝ] E r) : Prop where
  minimum : (model.data w).Minimizer w n P
  position : Position P K L C
  admissible : Admissible w T K L
  least : ∀ (R : Bodies n) (X Y Z : ConvexBody (E n)) (H : E n →L[ℝ] E r),
    (model.data w).Minimizer w n R → Position R X Y Z → Admissible w H X Y →
    widthSum T K L C ≤ widthSum H X Y Z

private theorem width_scaled (T : E n →L[ℝ] E r) (X : ConvexBody (E n)) (ht : 0 < t) :
    W (t⁻¹ • T) (t • X) = W T X := by
  have he : (t • X).map (t⁻¹ • T) = X.map T := by
    apply ConvexBody.ext
    rw [coe_map,coe_smul,coe_map]
    change (t⁻¹ • T) '' ((t • ·) '' (X : Set (E n))) = _
    rw [image_image]
    simp only [smul_apply,map_smul,smul_inv_smul₀ ht.ne']
  simp only [W,imageWidth,he]

private theorem feasible_scaled (hn : 0 < n) (ht : 0 < t) (he : t^n * p.val = 1)
    (hf : Feasible T μ p.val) :
    Feasible (t⁻¹ • T) (ENNReal.ofReal (t^(n-1)) • μ) 1 := by
  intro X hx
  let H := t⁻¹ • X
  have hi : ∀ y ∈ H, ‖T y‖ ≤ 1 := by
    intro y hy
    change y ∈ (↑(t⁻¹ • X) : Set (E n)) at hy
    rw [coe_smul] at hy
    obtain ⟨x,hx',rfl⟩ := hy
    rw [map_smul]
    exact hx x hx'
  have hid : X = t • H := by
    apply ConvexBody.ext
    unfold H
    rw [coe_smul,coe_smul,smul_inv_smul₀ ht.ne']
  rw [hid,scale_pair hn ht he]
  exact (div_le_one p.property.1).mpr (hf H hi)

private theorem feasible_factor (hf : Feasible T μ c) (hc : 0 < c)
    (p : Ioo (0 : ℝ) 1) : Feasible ((c / p.val) • T) μ p.val := by
  have h := hf.smul (div_pos hc p.property.1)
  rwa [div_div_eq_mul_div,mul_div_cancel_left₀ _ hc.ne'] at h

/-- On each piece the cost share is strictly positive. The same
comparison applies to both pieces before summing. -/
theorem Selected.compare (sel : Selected w P K L C T) (hn : 0 < n)
    (hw : 1/2 < w) (hw' : w < 1) (hd : (model.data w).D n < 1)
    (A : CutPiece pos u p) (ha : OptimalPiece w A μ ν)
    (hf : Feasible T (inherited ⟨0,pos.inside⟩ μ u p) c) :
    0 < c ∧ p.val * widthSum T K L C ≤ c * widthSum T A.X A.Y A.Z := by
  obtain ⟨t,a,R,ht,he,hi,hr,hpos⟩ := ha.normalize hn sel.minimum
  have hs := scale_contacts hn ht he a hi (A.volume.trans ha.overlap) ha.split
    ha.left ha.right ha.second
  have hm := (hpos.contacts_nonzero hn model hw hw' hr hd hs hs.symm).1
  have := isFiniteMeasure_of_le (areaMeasure (n-1) A.Z)
    ((Measure.le_add_right le_rfl).trans_eq ha.split.symm)
  have hc : 0 < c := hf.pos (by intro h; rw [h,smul_zero] at hm; exact hm rfl)
  have hf' := feasible_scaled hn ht he (feasible_factor hf hc p)
  have had := (hpos.admissible_iff hn hw hw' hr hs _).1.mpr hf'
  have h := sel.least _ _ _ _ _ hr hpos had
  have hcp := (div_pos hc p.property.1).le
  simp only [widthSum,width_scaled _ _ ht,W_vadd,W_smul_of_nonneg _ _ hcp] at h
  rw [← mul_add,← mul_add,div_mul_eq_mul_div] at h
  exact ⟨hc, (mul_comm _ _).trans_le ((le_div_iff₀ p.property.1).mp h)⟩

end Dar.Selection
