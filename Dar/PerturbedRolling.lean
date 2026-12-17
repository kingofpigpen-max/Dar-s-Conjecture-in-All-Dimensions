module

public import Dar.PerturbedComparison
public import Dar.RollingSummand

@[expose] public section

/-!
# The regularity of perturbed minimizers

The positive part of the Euler equation controls the area measure of
the enlarged sum. The ball summand then follows from the comparison
of the two Monge–Ampère measures.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise ENNReal

namespace Dar.Perturbed
open Competitor

variable {j : ℕ} {ε w : ℝ} {K₀ L₀ K L : ConvexBody (E (j+1))}

theorem width_pos (hj : 1 ≤ j) (h : Normalized K L) : 0 < width (K+L) := by
  have hb := v_pos (K := unitBall (j+1)) ⟨0,zero_mem_interior_unitBall _⟩
  apply div_pos
  · exact (mul_pos (pow_pos hb _) (h.sum_pos (Nat.succ_pos j))).trans_le
      (minkowski (by omega) _ _)
  · rw [← v_pow (Nat.succ_pos j)]
    exact pow_pos hb _

private theorem centered_summand (h : Minimizer w ε K₀ L₀ K L)
    (hj : 1 ≤ j) (hw : 1/2 < w) (hw' : w < 1) (hε : 0 < ε)
    (hi : (0 : E (j+1)) ∈ interior ((K : Set (E (j+1))) ∩ L)) :
    ∃ (s : ℝ) (Y : ConvexBody (E (j+1))), 0 < s ∧ K = Y + s • unitBall (j+1) := by
  let C : ConvexBody (E (j+1)) := ⟨(K : Set (E (j+1))) ∩ L,K.convex.inter L.convex,
    K.isCompact.inter_right L.isClosed,⟨0,interior_subset hi⟩⟩
  have hn := Nat.succ_pos j
  obtain ⟨μ,ν,hs,hm,hb,ha,hd⟩ :=
    (maximum_iff_balanced_lp hn K L C rfl hi).mp (by
      rw [show volume.real (C : Set (E (j+1))) = 1 from h.unit]
      exact h.maximum)
  have hx : Contacts K L C μ ν := ⟨hi,h.unit,hs,ha,hd,hb⟩
  rw [interior_inter] at hi
  have ha' := div_pos (h.toNormalized.prefactor_pos hw hε.le)
    ((pow_pos (v_pos h.toNormalized.left) _).trans_eq (v_pow hn K))
  have hr := h.ratio_pos hn
  have hσ : 0 < σ ε (K+L) := mul_pos (sq_pos_of_pos hε) (width_pos hj h.toNormalized)
  apply Rolling.summand (by omega) hi.1 hi.2 hσ (div_pos hr ha')
  have hle := (Measure.le_add_right (le_refl _)).trans (h.area_lower hj hw hw' hε.le hx hi.1)
  intro s
  have ht := hle s
  simp only [charged,smul_apply,smul_eq_mul,Z] at ht ⊢
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ha').ne'
    ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc,← ENNReal.ofReal_mul ha'.le,mul_div_cancel₀ _ ha'.ne']
  exact ht

theorem Minimizer.summand (h : Minimizer w ε K₀ L₀ K L)
    (hj : 1 ≤ j) (hw : 1/2 < w) (hw' : w < 1) (hε : 0 < ε) :
    ∃ (s : ℝ) (Y : ConvexBody (E (j+1))), 0 < s ∧ K = Y + s • unitBall (j+1) := by
  obtain ⟨x,hx⟩ := h.toNormalized.interior_inter_nonempty
  have hi : (0 : E (j+1)) ∈ interior
      ((↑(-x +ᵥ K) : Set (E (j+1))) ∩ (↑(-x +ᵥ L) : Set (E (j+1)))) := by
    rw [coe_vadd,coe_vadd,← vadd_set_inter,interior_vadd]
    exact ⟨x,hx,neg_add_cancel x⟩
  obtain ⟨s,Y,hp,he⟩ := centered_summand (h.vadd (-x)) hj hw hw' hε hi
  refine ⟨s,x +ᵥ Y,hp,?_⟩
  calc
    K = x +ᵥ (-x +ᵥ K) := by rw [← add_vadd,add_neg_cancel,zero_vadd]
    _ = (x +ᵥ Y) + s • unitBall (j+1) := by
      rw [he]
      apply SetLike.coe_injective
      rw [coe_vadd,coe_add,coe_add,coe_vadd]
      ext t
      constructor
      · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
        exact ⟨_,⟨a,ha,rfl⟩,b,hb,add_assoc x a b⟩
      · rintro ⟨_,⟨a,ha,rfl⟩,b,hb,rfl⟩
        exact ⟨_,⟨a,ha,b,hb,rfl⟩,(add_assoc x a b).symm⟩

theorem Minimizer.ball_summands (h : Minimizer w ε K₀ L₀ K L)
    (hj : 1 ≤ j) (hw : 1/2 < w) (hw' : w < 1) (hε : 0 < ε) :
    (∃ (s : ℝ) (Y : ConvexBody (E (j+1))), 0 < s ∧ K = Y + s • unitBall (j+1)) ∧
    (∃ (s : ℝ) (Y : ConvexBody (E (j+1))), 0 < s ∧ L = Y + s • unitBall (j+1)) :=
  ⟨h.summand hj hw hw' hε,h.swap.summand hj hw hw' hε⟩

end Dar.Perturbed
