module

public import Dar.CylinderVariation
public import Dar.OverlapVariation
public import Dar.WidthChoice

@[expose] public section

/-!
# Transfer of the selection criterion

Enlarging the first summand by a Minkowski test body enlarges its
linear image by the same projected test. The overlap is at most the
part of the second summand inside this cylinder. If that volume is
unchanged, the contact estimate for the original pair bounds the
selection cost of the new pair.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise

namespace Dar.Selection
open Competitor Dar.Dual

variable {n r : ℕ} {w : ℝ} {P Q : Bodies n}
  {K L C X Y Z : ConvexBody (E n)} {μ ν : Measure (U n)} {T : E n →L[ℝ] E r}

/-- An enlarged projected body gives an upper estimate valid for all
translations of the second body. -/
private theorem projected_bound (hn : 2 ≤ n) (hc : Contacts K L C μ ν)
    (hs : ∀ u ∈ μ.support, u.val ∈ (LinearMap.ker T.toLinearMap)ᗮ)
    (hK : T '' (K : Set (E n)) = T '' (X : Set (E n)))
    (hvol : ∀ A : Set (E r), IsCompact A → ∀ z : E n,
      volume ((z +ᵥ (Y : Set (E n))) ∩ T ⁻¹' A) =
      volume ((z +ᵥ (L : Set (E n))) ∩ T ⁻¹' A))
    (H : ConvexBody (E n)) (hH : (0 : E n) ∈ H) (t : ℝ) (ht : 0 ≤ t) (z : E n) :
    volume.real ((↑(X + t • H) : Set (E n)) ∩ (z +ᵥ (Y : Set (E n)))) ≤
      (1 + t * pair μ H) ^ n := by
  let A := T '' (↑(K + t • H) : Set (E n))
  have ha : IsCompact A := (K + t • H).isCompact.image T.continuous
  have he : A = T '' (↑(X + t • H) : Set (E n)) := by
    unfold A
    rw [coe_add, coe_add, Set.image_add T, Set.image_add T, hK]
  have hi : (↑(X + t • H) : Set (E n)) ∩ (z +ᵥ (Y : Set (E n))) ⊆
      (z +ᵥ (Y : Set (E n))) ∩ T ⁻¹' A := by
    rw [he]
    exact fun x hx => ⟨hx.2,mem_image_of_mem T hx.1⟩
  have hm := measureReal_mono (μ := volume) hi
    (measure_ne_top_of_subset inter_subset_left (Y.isCompact.vadd z).measure_lt_top.ne)
  rw [Measure.real, Measure.real, hvol A ha z] at hm
  exact hm.trans (hc.cylinder_variation hn T hs H hH ht z)

/-- For every test body the original pairing bounds the new cost. To
use the variation, first translate the test to contain the origin.
Both the pairing and the cost are unchanged by this translation. -/
theorem transfer_cost (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (hc : Contacts K L C μ ν)
    (hs : ∀ u ∈ μ.support, u.val ∈ (LinearMap.ker T.toLinearMap)ᗮ)
    (pos' : Position Q X Y Z) (hq : (model.data w).Minimizer w n Q)
    (hK : T '' (K : Set (E n)) = T '' (X : Set (E n)))
    (hvol : ∀ A : Set (E r), IsCompact A → ∀ z : E n,
      volume ((z +ᵥ (Y : Set (E n))) ∩ T ⁻¹' A) =
      volume ((z +ᵥ (L : Set (E n))) ∩ T ⁻¹' A))
    (H : ConvexBody (E n)) : cost w X Y H ≤ (2*w-1) * pair μ H := by
  obtain ⟨x,hx⟩ := H.nonempty
  have h₀ : (0 : E n) ∈ (-x) +ᵥ H := by
    rw [← SetLike.mem_coe, coe_vadd]
    exact ⟨x,hx,neg_add_cancel _⟩
  have hp : 0 ≤ pair μ ((-x) +ᵥ H) := by
    apply mul_nonneg (by positivity)
    apply integral_nonneg
    intro u
    simpa only [h, inner_zero_left, Pi.zero_apply] using inner_le_innerSupportFun u.val h₀
  have h := pos'.overlap_variation hn hw hw' hq h₀ hp
    (projected_bound hn hc hs hK hvol _ h₀)
  have := hc.finite
  rw [Cut.pair_vadd hc.symm.balance] at h
  have he := cost_translate (by omega) w 0 0 (-x) X Y H
  rw [zero_vadd, zero_vadd] at he
  exact he.symm.trans_le h

private theorem width_eq (he : T '' (K : Set (E n)) = T '' (X : Set (E n))) :
    W T K = W T X := by
  have hm : K.map T = X.map T := by
    apply ConvexBody.ext
    rw [coe_map,coe_map,he]
  simp only [W,imageWidth,hm]

/-- The selected position is preserved by a change of fibers that
preserves all three images and the projected volume of the second body. -/
theorem Selected.transfer (sel : Selected w P K L C T)
    (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (hc : Contacts K L C μ ν) (pos' : Position Q X Y Z)
    (hq : (model.data w).Minimizer w n Q)
    (hK : T '' (K : Set (E n)) = T '' (X : Set (E n)))
    (hL : T '' (L : Set (E n)) = T '' (Y : Set (E n)))
    (hC : T '' (C : Set (E n)) = T '' (Z : Set (E n)))
    (hvol : ∀ A : Set (E r), IsCompact A → ∀ z : E n,
      volume ((z +ᵥ (Y : Set (E n))) ∩ T ⁻¹' A) =
      volume ((z +ᵥ (L : Set (E n))) ∩ T ⁻¹' A)) :
    Selected w Q X Y Z T := by
  refine ⟨hq,pos',?_,?_⟩
  · have := hc.finite
    have hf := (sel.position.admissible_iff (by omega) hw hw' sel.minimum hc T).1.mp sel.admissible
    intro H hH
    exact (transfer_cost hn hw hw' hc hf.support pos' hq hK hvol H).trans
      (mul_le_of_le_one_right (by linarith) (hf H hH))
  · intro R A B D F hr hpos had
    have he : widthSum T K L C = widthSum T X Y Z := by
      rw [widthSum,widthSum,width_eq hK,width_eq hL,width_eq hC]
    exact he.symm.trans_le (sel.least R A B D F hr hpos had)

end Dar.Selection
