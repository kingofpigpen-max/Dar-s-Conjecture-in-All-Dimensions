module

public import Dar.Index
public import Dar.Vanishing

@[expose] public section

/-!
# From the homology of the two levels to the cap index

The two levels are chosen at the same origin and on the same pair of
bodies. The groups at the ends of the range of degrees come from Lemma 6.1.
Only dimensions at least four use the energy estimates of Appendix K.
The alternatives in the restriction argument are the maps supplied by
the geometric retractions and Alexander duality in Lemma 6.3.
-/

open Set

namespace Dar.Vanishing

/-- The lower level is the level in the index formula. The upper level is
chosen sufficiently close to it for the inclusion to induce a surjection.
The subset E of the normal sphere S represents the subsphere S(E). -/
structure Levels where
  S : Type
  [topology : TopologicalSpace S]
  [compact : CompactSpace S]
  [inhabited : Nonempty S]
  P : Supports S
  A : Homology.{0, 0} S
  E : Set S
  low : ℝ
  high : ℝ
  positive : 0 < low
  gap : low < high

attribute [instance] Levels.topology Levels.compact Levels.inhabited

namespace Levels

variable (D : Levels)

def restricted (γ : ℝ) : Set D.S := D.P.level γ ∩ D.E

theorem nested : D.restricted D.high ⊆ D.restricted D.low :=
  inter_subset_inter_left D.E (D.P.antitone D.gap.le)

theorem subsphere (γ : ℝ) : D.restricted γ ⊆ D.P.level γ := inter_subset_left

def wholeMap (k : ℕ) := D.A.induced k (D.P.antitone D.gap.le)

def restrictedMap (k : ℕ) := D.A.induced k D.nested

/-- When the restricted set is a retract, its inclusion at the lower
level has a left inverse. The square of inclusions commutes by functoriality. -/
def Retracts : Prop :=
  ∀ k, ∃ p : D.A.group k (D.P.level D.low) →ₗ[ℝ] D.A.group k (D.restricted D.low),
    Function.LeftInverse p (D.A.induced k (D.subsphere D.low))

/-- The alternative retraction on the closed complements gives a natural
isomorphism with degree shifted by the codimension n − r. -/
def Shifted (n r : ℕ) : Prop :=
  ∀ k, k < r - 1 →
    ∃ u : D.A.group k (D.restricted D.high) ≃ₗ[ℝ]
        D.A.group (k + (n - r)) (D.P.level D.high),
    ∃ v : D.A.group k (D.restricted D.low) ≃ₗ[ℝ]
        D.A.group (k + (n - r)) (D.P.level D.low),
      ∀ x, v (D.restrictedMap k x) = D.wholeMap (k + (n - r)) (u x)

/-- In the exceptional case A = R in §6, both levels retract to the
same sphere. Its reduced homology in degree n − r − 1 is nontrivial. -/
def CommonSphere (n r : ℕ) : Prop :=
  ∃ Y : Set D.S, ∃ i : Y ⊆ D.P.level D.high,
    Nontrivial (D.A.group (n - r - 1) Y) ∧
    ∃ p : D.A.group (n - r - 1) (D.P.level D.low) →ₗ[ℝ] D.A.group (n - r - 1) Y,
      Function.LeftInverse p (D.A.induced (n - r - 1) (i.trans (D.P.antitone D.gap.le)))

/-- External inputs at a selected pair of levels. In dimension three
the field `middle` has a false premise, so no energy data are needed. -/
structure Facts (n r : ℕ) : Prop where
  rank_le : r ≤ n
  bottom : Subsingleton (D.A.group 0 (D.P.level D.low))
  top : ∀ k, n - 2 ≤ k → Subsingleton (D.A.group k (D.P.level D.low))
  middle : 4 ≤ n → ∃ b, 1 < b ∧ D.high < cutoff (n - 1) b ∧
    Nonempty (D.A.Regularization D.P n b)
  alternative : (D.restricted D.low).Nonempty ∨ D.CommonSphere n r
  restriction : D.Retracts ∨ D.Shifted n r
  upper : ∀ k, r - 1 ≤ k → Subsingleton (D.A.group k (D.restricted D.low))
  close : ∀ k, Function.Surjective (D.restrictedMap k)

variable {n r : ℕ}

/-- End degrees are handled directly. The remaining range of degrees
forces n ≥ 4 before the call to the energy theorem. -/
theorem whole_zero (h : D.Facts n r) (k : ℕ) : D.wholeMap k = 0 := by
  by_cases hk : k = 0
  · subst k
    let := h.bottom
    exact LinearMap.ext fun _ => Subsingleton.elim _ _
  by_cases htop : n - 2 ≤ k
  · let := h.top k htop
    exact LinearMap.ext fun _ => Subsingleton.elim _ _
  have hn : 4 ≤ n := by omega
  obtain ⟨b, hb, hsmall, ⟨R⟩⟩ := h.middle hn
  exact D.A.inclusion_zero hn hb R (by omega : 1 ≤ k) (by omega) D.positive D.gap hsmall

theorem nonempty (h : D.Facts n r) : (D.restricted D.low).Nonempty := by
  rcases h.alternative with hne | ⟨Y, i, hY, p, hp⟩
  · exact hne
  let k := n - r - 1
  obtain ⟨x, y, hxy⟩ := hY.exists_pair_ne
  exfalso
  apply hxy
  apply hp.injective
  rw [← D.A.comp k i (D.P.antitone D.gap.le), ← D.A.comp k i (D.P.antitone D.gap.le)]
  change D.wholeMap k _ = D.wholeMap k _
  rw [D.whole_zero h k]
  rfl

theorem restricted_zero (h : D.Facts n r) (k : ℕ) : D.restrictedMap k = 0 := by
  by_cases htop : r - 1 ≤ k
  · let := h.upper k htop
    exact LinearMap.ext fun _ => Subsingleton.elim _ _
  apply LinearMap.ext
  intro x
  rcases h.restriction with hret | hshift
  · obtain ⟨p, hp⟩ := hret k
    apply hp.injective
    rw [LinearMap.zero_apply, map_zero]
    change D.A.induced k (D.subsphere D.low) (D.A.induced k D.nested x) = 0
    rw [D.A.comp, ← D.A.comp k (D.subsphere D.high) (D.P.antitone D.gap.le)]
    change D.wholeMap k _ = 0
    rw [D.whole_zero h k]
    rfl
  · obtain ⟨u, v, hv⟩ := hshift k (lt_of_not_ge htop)
    apply v.injective
    rw [hv, D.whole_zero h, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- The close-level map is both zero and onto. -/
theorem reduced_trivial (h : D.Facts n r) (k : ℕ) :
    Subsingleton (D.A.group k (D.restricted D.low)) := by
  constructor
  intro x y
  obtain ⟨u, rfl⟩ := h.close k x
  obtain ⟨v, rfl⟩ := h.close k y
  rw [D.restricted_zero h k]
  rfl

/-- Euler characteristic from the real reduced Betti numbers. For a
nonempty set the ordinary degree-zero term has one extra dimension. -/
noncomputable def euler (n : ℕ) : ℤ := by
  classical
  exact (if (D.restricted D.low).Nonempty then 1 else 0) +
    ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k *
      (Module.finrank ℝ (D.A.group k (D.restricted D.low)) : ℤ)

theorem euler_one (h : D.Facts n r) : D.euler n = 1 := by
  classical
  unfold euler
  rw [ite_eq_left (D.nonempty h), Finset.sum_eq_zero, add_zero]
  intro k _
  let := D.reduced_trivial h k
  simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

end Levels

end Dar.Vanishing

namespace Dar.DimData

variable {W : ℕ → Type*} (F : DimData W)

/-- The selected datum fixes the pair, origin, levels and cap parameter.
The geometric inputs now give maps and energy estimates. The value of
the Euler characteristic is computed from their consequences. -/
structure EulerInputs (a : ℝ) (T : ℕ → Type*) where
  rank : ∀ n, W n → ℕ
  admissible : ∀ n, W n → T n → Prop
  levels : ∀ n, T n → Vanishing.Levels
  degree : ∀ n, T n → ℤ
  positive : ∀ j, 2 ≤ j → F.D (j + 1) < 1 →
    ∀ w, F.Minimizer a (j + 1) w → 1 ≤ rank (j + 1) w
  line : ∀ j, 2 ≤ j → F.D (j + 1) < 1 →
    ∀ w, F.Minimizer a (j + 1) w → (rank (j + 1) w = 1 ↔ F.rankOne (j + 1) w)
  select : ∀ j w, F.HighMinimizer a rank j w → ∃ t, admissible (j + 1) w t
  facts : ∀ j w, F.HighMinimizer a rank j w →
    ∀ t, admissible (j + 1) w t → (levels (j + 1) t).Facts (j + 1) (rank (j + 1) w)
  index : ∀ j w, F.HighMinimizer a rank j w →
    ∀ t, admissible (j + 1) w t →
      (levels (j + 1) t).euler (j + 1) = 1 + (-1) ^ (rank (j + 1) w - 1) * degree (j + 1) t
  oddDegree : ∀ j w, F.HighMinimizer a rank j w →
    ∀ t, admissible (j + 1) w t → Odd (degree (j + 1) t)

variable {F} {a : ℝ} {T : ℕ → Type*}

/-- Supply the homology conclusion of the cap argument from the two
levels of the selected datum. -/
noncomputable def EulerInputs.toIndexInputs (I : F.EulerInputs a T)
    (ha : ∀ j, 2 ≤ j → F.D (j + 1) < 1 → ∃ w : W (j + 1), F.Minimizer a (j + 1) w) : F.IndexInputs a T where
  rank := I.rank
  admissible := I.admissible
  euler n t := (I.levels n t).euler n
  degree := I.degree
  attain := ha
  positive := I.positive
  line := I.line
  select := I.select
  homology j w h t ht := (I.levels (j + 1) t).euler_one (I.facts j w h t ht)
  index := I.index
  oddDegree := I.oddDegree

theorem EulerInputs.rankOneExists (I : F.EulerInputs a T)
    (ha : ∀ j, 2 ≤ j → F.D (j + 1) < 1 → ∃ w : W (j + 1), F.Minimizer a (j + 1) w) : F.RankOneExists a :=
  F.rankOne_of_index (I.toIndexInputs ha)

end Dar.DimData
