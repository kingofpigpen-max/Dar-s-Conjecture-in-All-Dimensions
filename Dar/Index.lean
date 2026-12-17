module

public import Dar.Induction

@[expose] public section

/-!
# The least rank and the cap index

The geometric statements of §§5–7 are hypotheses. The least-rank choice
and the parity argument below use neither projections nor a comparison
with the best constant in the preceding dimension.
-/

namespace Dar

/-- The cap index at odd degree gives an even Euler characteristic. -/
theorem cap_index_even {r : ℕ} {χ d : ℤ}
    (hindex : χ = 1 + (-1) ^ (r - 1) * d) (hodd : Odd d) : Even χ := by
  rw [hindex]
  exact odd_one.add_odd (odd_neg_one.pow.mul hodd)

namespace DimData

variable {W : ℕ → Type*} (F : DimData W)

/-- The hypothetical least-rank case to which the geometric argument
applies. Ranks are compared among all normalized minimizing pairs. -/
def HighMinimizer (a : ℝ) (rank : ∀ n, W n → ℕ) (j : ℕ) (w : W (j + 1)) : Prop :=
  2 ≤ j ∧ F.D (j + 1) < 1 ∧ F.Minimizer a (j + 1) w ∧
    (∀ v : W (j + 1), F.Minimizer a (j + 1) v → rank (j + 1) w ≤ rank (j + 1) v) ∧
    2 ≤ rank (j + 1) w

/-- Rank is the smaller of the two contact dimensions, allowing interchange
of the bodies. A datum in `T n` records the further choice of minimizing
pair of the same rank, origin, level and cap parameter. All three conclusions
refer to the same admissible datum. -/
structure IndexInputs (a : ℝ) (T : ℕ → Type*) where
  rank : ∀ n, W n → ℕ
  admissible : ∀ n, W n → T n → Prop
  euler : ∀ n, T n → ℤ
  degree : ∀ n, T n → ℤ
  attain : ∀ j, 2 ≤ j → F.D (j + 1) < 1 → ∃ w : W (j + 1), F.Minimizer a (j + 1) w
  positive : ∀ j, 2 ≤ j → F.D (j + 1) < 1 →
    ∀ w, F.Minimizer a (j + 1) w → 1 ≤ rank (j + 1) w
  line : ∀ j, 2 ≤ j → F.D (j + 1) < 1 →
    ∀ w, F.Minimizer a (j + 1) w → (rank (j + 1) w = 1 ↔ F.rankOne (j + 1) w)
  select : ∀ j w, F.HighMinimizer a rank j w → ∃ t, admissible (j + 1) w t
  homology : ∀ j w, F.HighMinimizer a rank j w →
    ∀ t, admissible (j + 1) w t → euler (j + 1) t = 1
  index : ∀ j w, F.HighMinimizer a rank j w →
    ∀ t, admissible (j + 1) w t →
      euler (j + 1) t = 1 + (-1) ^ (rank (j + 1) w - 1) * degree (j + 1) t
  oddDegree : ∀ j w, F.HighMinimizer a rank j w →
    ∀ t, admissible (j + 1) w t → Odd (degree (j + 1) t)

/-- Choose the least attained rank before invoking the geometric inputs. -/
theorem rankOne_of_index {a : ℝ} {T : ℕ → Type*} (I : F.IndexInputs a T) :
    F.RankOneExists a := by
  classical
  intro j hj hsub
  obtain ⟨u, hu⟩ := I.attain j hj hsub
  have ranks : ∃ r : ℕ, ∃ w : W (j + 1), F.Minimizer a (j + 1) w ∧ I.rank (j + 1) w = r :=
    ⟨_, u, hu, rfl⟩
  obtain ⟨w, hw, hr⟩ := Nat.find_spec ranks
  refine ⟨w, hw, (I.line j hj hsub w hw).mp ?_⟩
  rcases Nat.eq_or_lt_of_le (I.positive j hj hsub w hw) with heq | hlt
  · exact heq.symm
  have high : F.HighMinimizer a I.rank j w := by
    refine ⟨hj, hsub, hw, ?_, Nat.succ_le_of_lt hlt⟩
    intro v hv
    rw [hr]
    exact Nat.find_min' ranks ⟨v, hv, rfl⟩
  obtain ⟨t, ht⟩ := I.select j w high
  have heven := cap_index_even (I.index j w high t ht) (I.oddDegree j w high t ht)
  rw [I.homology j w high t ht] at heven
  exact (Int.not_even_one heven).elim

end DimData

end Dar
