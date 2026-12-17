module

public import Dar.LevelRestriction

@[expose] public section

/-!
# Comparing the homology of actual support levels

The geometric conclusions hold independently of regularization and of
the choice of a close higher level. The regularization estimates suffice
to kill the inclusion map. Surjectivity is used only to conclude that
the lower level itself has trivial reduced homology.
-/

open Set Module
open scoped Pointwise

namespace Dar.Vanishing.Levels

variable (D : Levels)

/-- The geometric conclusions at the ends of the range of degrees and
the alternative in the restriction argument. -/
structure Comparison (n r : ℕ) : Prop where
  rank_le : r ≤ n
  bottom : Subsingleton (D.A.group 0 (D.P.level D.low))
  top : ∀ k, n - 2 ≤ k → Subsingleton (D.A.group k (D.P.level D.low))
  alternative : (D.restricted D.low).Nonempty ∨ D.CommonSphere n r
  restriction : D.Retracts ∨ D.Shifted n r
  upper : ∀ k, r - 1 ≤ k → Subsingleton (D.A.group k (D.restricted D.low))

/-- No regularization data are required in dimension three. -/
def Middle (n : ℕ) : Prop :=
  4 ≤ n → ∃ b, 1 < b ∧ D.high < cutoff (n - 1) b ∧ Nonempty (D.A.Regularization D.P n b)

namespace Comparison

variable {D} {n r : ℕ} (hc : D.Comparison n r)

theorem facts (h : D.Comparison n r) (hm : D.Middle n)
    (hs : ∀ k, Function.Surjective (D.restrictedMap k)) : D.Facts n r :=
  ⟨h.rank_le,h.bottom,h.top,hm,h.alternative,h.restriction,h.upper,hs⟩

include hc

theorem whole_zero (hm : D.Middle n) (k : ℕ) : D.wholeMap k = 0 := by
  by_cases hk : k = 0
  · subst k
    let := hc.bottom
    exact LinearMap.ext fun _ => Subsingleton.elim _ _
  by_cases ht : n - 2 ≤ k
  · let := hc.top k ht
    exact LinearMap.ext fun _ => Subsingleton.elim _ _
  have hn : 4 ≤ n := by omega
  obtain ⟨b,hb,hb',⟨R⟩⟩ := hm hn
  exact D.A.inclusion_zero hn hb R (by omega) (by omega) D.positive D.gap hb'

/-- The common sphere would give a nonzero class surviving inclusion. -/
theorem nonempty (hm : D.Middle n) : (D.restricted D.low).Nonempty := by
  rcases hc.alternative with he | ⟨Y,i,hY,p,hp⟩
  · exact he
  let k := n-r-1
  obtain ⟨x,y,hxy⟩ := hY.exists_pair_ne
  exfalso
  apply hxy
  apply hp.injective
  rw [← D.A.comp k i (D.P.antitone D.gap.le),← D.A.comp k i (D.P.antitone D.gap.le)]
  change D.wholeMap k _ = D.wholeMap k _
  rw [hc.whole_zero hm k]
  rfl

theorem restricted_zero (hm : D.Middle n) (k : ℕ) : D.restrictedMap k = 0 := by
  by_cases ht : r-1 ≤ k
  · let := hc.upper k ht
    exact LinearMap.ext fun _ => Subsingleton.elim _ _
  apply LinearMap.ext
  intro x
  rcases hc.restriction with h | h
  · obtain ⟨p,hp⟩ := h k
    apply hp.injective
    rw [LinearMap.zero_apply,map_zero]
    change D.A.induced k (D.subsphere D.low) (D.A.induced k D.nested x) = 0
    rw [D.A.comp,← D.A.comp k (D.subsphere D.high) (D.P.antitone D.gap.le)]
    change D.wholeMap k _ = 0
    rw [hc.whole_zero hm k]
    rfl
  · obtain ⟨u,v,hv⟩ := h k (lt_of_not_ge ht)
    apply v.injective
    rw [hv,hc.whole_zero hm,LinearMap.zero_apply,LinearMap.zero_apply,map_zero]

end Comparison
end Dar.Vanishing.Levels

namespace Dar.Configuration
open Competitor Schwarz Vanishing

variable {j r : ℕ} {w : ℝ} (A : Configuration w j r)
variable (P : Supports (U (j+1))) {lo hi : ℝ}

/-- Two levels with real reduced singular homology and the actual
horizontal subsphere of the configuration. -/
noncomputable def levels (hl : 0 < lo) (hg : lo < hi) : Levels where
  S := U (j+1)
  inhabited := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  P := P
  A := singular _
  E := horizontal A.vertical
  low := lo
  high := hi
  positive := hl
  gap := hg

theorem level_comparison (hl : 0 < lo) (hg : lo < hi)
    (hc : IsConnected (P.level lo)) (hc' : IsConnected (P.level lo)ᶜ)
    (hp : ¬horizontal A.vertical ⊆ P.level lo)
    (hr : LevelRetraction A.vertical (P.level hi) (P.level lo)) :
    (A.levels P hl hg).Comparison (j+1) r := by
  have hdE : finrank ℝ (E (j+1)) = j+1 := finrank_euclideanSpace_fin
  have hdS : finrank ℝ A.verticalᗮ = r := A.rank
  have hd := A.verticalᗮ.finrank_le
  have hw := A.vertical.finrank_add_finrank_orthogonal
  have hw' : finrank ℝ A.vertical = j+1-r := by omega
  have hu (k : ℕ) (hk : r - 1 ≤ k) := singular_sphere_upper_image
    (horizontalInclusion A.vertical) (isEmbedding_horizontalInclusion _)
    (range_horizontalInclusion _) (P.isOpen_level lo) hp
    (show finrank ℝ A.verticalᗮ - 1 ≤ k by rwa [hdS])
  refine ⟨by omega,singular_zero_sphere (P.isOpen_level lo) hc,
    fun k hk => singular_sphere_top (P.isOpen_level lo) hc' (by rwa [hdE]),?_,?_,hu⟩
  · rcases hr with h | ⟨_,_,h⟩
    · left
      obtain ⟨f,_⟩ := h
      obtain ⟨u,hu⟩ := hc.nonempty
      exact ⟨_,(f ⟨u,hu⟩).property⟩
    · rcases (P.level lo ∩ horizontal A.vertical).eq_empty_or_nonempty with he | he
      · obtain ⟨Z,hz,hn,i,hi'⟩ := h he
        right
        rw [hw'] at hn
        exact ⟨Z,hz,hn,hi'.leftInverse _⟩
      · exact Or.inl he
  · rcases hr with h | ⟨h₁,h₂,_⟩
    · exact Or.inl h.leftInverse
    · right
      intro k hk
      have ht := singular_shift_image (horizontalInclusion A.vertical)
        (isEmbedding_horizontalInclusion _) (range_horizontalInclusion _)
        (P.antitone hg.le) (P.isOpen_level hi) (P.isOpen_level lo) hp h₁ h₂ hd k
        (by rwa [hdS])
      rw [hdE,hdS] at ht
      exact ht

end Dar.Configuration
