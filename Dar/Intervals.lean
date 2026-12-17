module

public import Dar.Boxes
public import Dar.Descent

@[expose] public section

/-!
# The interval case

In dimension one, the coordinate map takes a compact convex set with
interior onto a nondegenerate closed interval. The box theorem therefore
applies directly. The induction in higher dimensions starts in the plane.
-/

open Set

namespace Dar

private theorem interval_box {K : Set (Space 1)} (hk : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) :
    ∃ u a : Space 1, (∀ i, 0 < a i) ∧ K = Boxes.box u a := by
  have hne := hi.mono interior_subset
  have hf : Continuous (fun x : Space 1 => x 0) := continuous_apply _
  obtain ⟨u, hu, hmin⟩ := hk.exists_isMinOn hne hf.continuousOn
  obtain ⟨v, hv, hmax⟩ := hk.exists_isMaxOn hne hf.continuousOn
  have hconv : Convex ℝ ((fun x : Space 1 => x 0) '' K) :=
    hc.linear_image (LinearMap.proj 0)
  have hr : Icc (u 0) (v 0) ⊆ (fun x : Space 1 => x 0) '' K :=
    hconv.ordConnected.out ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
  have he : K = Icc u v := by
    ext x
    constructor
    · intro hx
      constructor
      · intro i
        rw [Subsingleton.elim i 0]
        exact hmin hx
      · intro i
        rw [Subsingleton.elim i 0]
        exact hmax hx
    · intro hx
      obtain ⟨y, hy, hyx⟩ := hr (show x 0 ∈ Icc (u 0) (v 0) from ⟨hx.1 0, hx.2 0⟩)
      have h : y = x := by
        funext i
        rw [Subsingleton.elim i 0]
        exact hyx
      exact h ▸ hy
  have hlt : u 0 < v 0 := by
    refine lt_of_le_of_ne (hmin hv) ?_
    intro heq
    have huv : u = v := by
      funext i
      rw [Subsingleton.elim i 0]
      exact heq
    rw [he, huv, Icc_self, interior_singleton] at hi
    exact not_nonempty_empty hi
  refine ⟨u, v - u, ?_, ?_⟩
  · intro i
    rw [Subsingleton.elim i 0]
    exact sub_pos.mpr hlt
  · rw [Boxes.box, add_sub_cancel, he]

/-- Dar's inequality for intervals in arbitrary relative position. -/
theorem Bodies.interval_dar (P : Bodies 1) : P.Bound := by
  obtain ⟨u, a, ha, hK⟩ := interval_box P.compactK P.convexK P.intK
  obtain ⟨v, b, hb, hL⟩ := interval_box P.compactL P.convexL P.intL
  exact Boxes.dar_of_boxes u v P (by decide) ha hb hK hL

/-- Combine the interval theorem with the dimension-two base and the
conditional induction for all higher dimensions. -/
theorem all_dimensions (h : Remaining) {n : ℕ} (hn : 1 ≤ n) (P : Bodies n) : P.Bound := by
  rcases eq_or_lt_of_le hn with h₁ | h₂
  · subst n
    exact P.interval_dar
  · exact h.bound h₂ P

end Dar
