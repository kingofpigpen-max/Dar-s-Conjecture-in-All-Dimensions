module

public import Dar.WidthChoice

@[expose] public section

/-!
# Rigidity under a pure cut

The two cylinder bounds add to one. On the other hand their sum
cannot be less than one after comparison with the selected pair.
Thus no one of the three projected bodies can shrink on either piece.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Selection
open Competitor Dar.Cut

variable {n r : ℕ} {K L C : ConvexBody (E n)} {P : Bodies n} {w : ℝ}
variable {μ ν : Measure (U n)} {u : U n} {p : Ioo (0 : ℝ) 1} {pos : Position P K L C}
variable {T : E n →L[ℝ] E r}

private theorem width_le (A : CutPiece pos u p) (ha : OptimalPiece w A μ ν)
    (T : E n →L[ℝ] E r) : widthSum T A.X A.Y A.Z ≤ widthSum T K L C := by
  obtain ⟨a,he⟩ := ha.shape
  unfold widthSum
  rw [he,W_vadd,A.left,A.right]
  exact add_le_add (add_le_add (W_mono T (fun _ hx => hx.1)) (W_mono T (fun _ hx => hx.1)))
    (W_mono T (fun _ hx => hx.1))

private theorem width_eq {p q a b X Y Z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1) (hpq : p+q = 1)
    (hX : X ≤ Z) (hY : Y ≤ Z) (hx : p * Z ≤ a * X) (hy : q * Z ≤ b * Y) : X = Z := by
  apply le_antisymm hX
  by_contra! h
  have hl := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha)
    (mul_le_mul_of_nonneg_left hY hb.le)
  have he := (add_le_add hx hy).trans_lt hl
  rw [← add_mul,← add_mul,hpq,hab] at he
  exact lt_irrefl _ he

private theorem same_image {X Y : ConvexBody (E n)} (T : E n →L[ℝ] E r)
    (hx : X ≤ Y) (he : W T X = W T Y) : T '' (X : Set (E n)) = T '' (Y : Set (E n)) :=
  by_contra fun h => (W_strict T hx h).ne he

private theorem three_images (T : E n →L[ℝ] E r) {X Y Z : ConvexBody (E n)}
    (hx : X ≤ K) (hy : Y ≤ L) (hz : Z ≤ C)
    (he : widthSum T X Y Z = widthSum T K L C) :
    T '' (X : Set (E n)) = T '' (K : Set (E n)) ∧
    T '' (Y : Set (E n)) = T '' (L : Set (E n)) ∧
    T '' (Z : Set (E n)) = T '' (C : Set (E n)) := by
  have h₁ := W_mono T hx
  have h₂ := W_mono T hy
  have h₃ := W_mono T hz
  unfold widthSum at he
  exact ⟨same_image T hx (by linarith),same_image T hy (by linarith),
    same_image T hz (by linarith)⟩

/-- A statement about the images before the pieces are translated
to a position of maximum intersection. -/
theorem Selected.images (sel : Selected w P K L C T) (hn : 2 ≤ n)
    (hw : 1/2 < w) (hw' : w < 1) (hd : (model.data w).D n < 1)
    (hc : Contacts K L C μ ν) (u : U n) (p : Ioo (0 : ℝ) 1)
    (hz : V ⟨0,sel.position.inside⟩ μ u p = 0) :
    T '' (capBody sel.position.left_nonempty u p : Set (E n)) = T '' (K : Set (E n)) ∧
    T '' (capBody sel.position.right_nonempty u p : Set (E n)) = T '' (L : Set (E n)) ∧
    T '' (capBody ⟨0,sel.position.inside⟩ u p : Set (E n)) = T '' (C : Set (E n)) := by
  have hn' : 0 < n := by omega
  have := hc.finite
  have hC : (interior (C : Set (E n))).Nonempty := ⟨0,sel.position.inside⟩
  have hμ : μ ≤ areaMeasure (n-1) C := by
    rw [← Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure hn' C hc.inside]
    exact (Measure.le_add_right le_rfl).trans_eq hc.split.symm
  let A := cutPiece sel.position u p
  let B := cutPiece sel.position (-u) (other p)
  obtain ⟨ha,hb⟩ := pure_cut hn hw hw' sel.minimum hc hc.symm A B hz
  have hf := (sel.position.admissible_iff hn' hw hw' sel.minimum hc T).1.mp sel.admissible
  have := isFiniteMeasure_of_le μ (inherited_le hC u p hμ)
  have := isFiniteMeasure_of_le μ (inherited_le hC (-u) (other p) hμ)
  obtain ⟨a,b,_,_,hab,fa,fb⟩ := hf.split (inherited_add hC u p hμ)
  obtain ⟨h₁,ha'⟩ := sel.compare hn' hw hw' hd A ha fa
  obtain ⟨h₂,hb'⟩ := sel.compare hn' hw hw' hd B hb fb
  have hpq : p.val + (other p).val = 1 := by simp [other]
  have he := width_eq h₁ h₂ hab hpq (width_le A ha T) (width_le B hb T) ha' hb'
  obtain ⟨c,hc'⟩ := ha.shape
  rw [A.left,A.right,hc'] at he
  unfold widthSum at he
  rw [W_vadd] at he
  exact three_images T (fun _ hx => hx.1) (fun _ hx => hx.1) (fun _ hx => hx.1) he

theorem cap_image_ne (T : E n →L[ℝ] E r)
    (hC : (interior (C : Set (E n))).Nonempty)
    (hu : u.val ∈ (LinearMap.ker T.toLinearMap)ᗮ) (p : Ioo (0 : ℝ) 1) :
    T '' (capBody hC u p : Set (E n)) ≠ T '' (C : Set (E n)) := by
  intro he
  obtain ⟨x,hx,heq⟩ := C.exists_mem_inner_eq_innerSupportFun (-u).val
  obtain ⟨y,hy,hyx⟩ := he.symm.subset (mem_image_of_mem T hx)
  have hk : y-x ∈ LinearMap.ker T.toLinearMap := by
    change T (y-x) = 0
    rw [map_sub,hyx,sub_self]
  have hz := (Submodule.mem_orthogonal _ _).mp hu _ hk
  rw [inner_sub_left] at hz
  have hl : capHeight hC u p ≤ ⟪y,u.val⟫ := hy.2
  have ht := (capHeight_bounds hC u p).1
  unfold h at ht
  rw [← heq,show (-u).val = -u.val from rfl,inner_neg_right] at ht
  linarith only [hz,hl,ht]

theorem Selected.nonzero (sel : Selected w P K L C T) (hn : 2 ≤ n)
    (hw : 1/2 < w) (hw' : w < 1) (hd : (model.data w).D n < 1)
    (hc : Contacts K L C μ ν) (u : U n) (hu : u.val ∈ (LinearMap.ker T.toLinearMap)ᗮ)
    (p : Ioo (0 : ℝ) 1) : V ⟨0,sel.position.inside⟩ μ u p ≠ 0 :=
  fun hz => cap_image_ne T ⟨0,sel.position.inside⟩ hu p (sel.images hn hw hw' hd hc u p hz).2.2

end Dar.Selection
