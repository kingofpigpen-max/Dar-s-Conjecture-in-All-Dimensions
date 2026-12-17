module

public import Dar.LevelOrigin
public import Dar.ShearVertical

@[expose] public section

/-!
# Retractions at two small levels

When the origin moves in the horizontal space, both affine fiber
radii acquire the same constant term. Thus the sign relevant to the
deformation is uniform for small levels and bounded displacements.
-/

open Set ConvexBody Module
open scoped Pointwise RealInnerProductSpace

namespace Dar
open Competitor Schwarz Vanishing

namespace Schwarz

variable {n : ℕ} {W : Submodule ℝ (E n)} {K C : ConvexBody (E n)}

/-- Moving the origin in the base space adds the same constant to
all the radii of an affine family of sections. -/
theorem HasRoundFibers.move {a : ℝ} {ℓ : Wᗮ}
    (hf : HasRoundFibers W K (fun x => a + ⟪ℓ,x⟫)) (z : Wᗮ) :
    HasRoundFibers W (-z.val +ᵥ K) (fun x => (a + ⟪ℓ,z⟫) + ⟪ℓ,x⟫) := by
  intro x hx
  have he : fiber W (-z.val +ᵥ K) x = fiber W K (z+x) := by
    ext y
    change x.val + y.val ∈ (↑(-z.val +ᵥ K) : Set (E n)) ↔ (z.val + x.val) + y.val ∈ K
    rw [coe_vadd,add_assoc]
    constructor
    · rintro ⟨w,hw,hw'⟩
      change -z.val+w = x.val + y.val at hw'
      rw [← hw',add_neg_cancel_left]
      exact hw
    · intro h
      exact ⟨_,h,neg_add_cancel_left _ _⟩
  rw [he] at hx ⊢
  simp only [hf _ hx,inner_add_right,add_assoc]

/-- The two deformations needed for the restriction step. In the
second case an empty restricted level gives a common vertical sphere. -/
def LevelRetraction (W : Submodule ℝ (E n)) (X Y : Set (U n)) : Prop :=
  Deforms (inter_subset_left : Y ∩ horizontal W ⊆ Y) ∨
  (NearRetract (horizontalInclusion W) Xᶜ ∧ NearRetract (horizontalInclusion W) Yᶜ ∧
    (Y ∩ horizontal W = ∅ → ∃ Z : Set (U n), Z ⊆ X ∧
      Nontrivial ((singular (U n)).group (finrank ℝ W - 1) Z) ∧ ∃ i : Z ⊆ Y, Deforms i))

theorem LevelRetraction.full {X Y : Set (U n)} (hd : ¬0 < finrank ℝ W) :
    LevelRetraction W X Y := by
  let : Subsingleton W := (finrank_eq_zero_iff_of_free ℝ W).mp (by omega)
  have h : Y ⊆ Y ∩ horizontal W := fun u hu =>
    ⟨hu,(ShearPath.mem_horizontal W).mpr (Subsingleton.elim _ _)⟩
  left
  refine ⟨ContinuousMap.inclusion h,rfl,?_⟩
  exact ContinuousMap.HomotopicRel.refl _

theorem LevelRetraction.positive (hd : 0 < finrank ℝ W) {a b β β' : ℝ} {ℓ : Wᗮ}
    (hf : HasRoundFibers W K (fun x => a + ⟪ℓ,x⟫))
    (hc : HasRoundFibers W C (fun x => b + ⟪ℓ,x⟫))
    (hβ : 0 < a - β*b) (hβ' : 0 < a - β'*b) :
    LevelRetraction W (level K C β') (level K C β) :=
  Or.inr ⟨near_compl ℓ hf hc hβ',near_compl ℓ hf hc hβ,fun he =>
    ⟨verticalTarget ℓ,vertical_subset ℓ hf hc hβ',vertical_nontrivial ℓ hd,
      vertical_subset ℓ hf hc hβ,retract_vertical_of_empty ℓ hf hc hβ he⟩⟩

end Schwarz

namespace Configuration

variable {j r : ℕ} {w : ℝ} (A : Configuration w j r)

theorem origin_retraction (hA : A.Affine) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : A.S, ‖z‖ < 1 → z.val ∈ interior (A.C : Set (E (j+1))) →
      ∀ lo hi : ℝ, 0 < lo → lo < hi → hi < δ →
        LevelRetraction A.vertical
          (level (-z.val +ᵥ A.K) (-z.val +ᵥ A.C) (1+hi))
          (level (-z.val +ᵥ A.K) (-z.val +ᵥ A.C) (1+lo)) := by
  by_cases hd : 0 < finrank ℝ A.vertical
  · obtain ⟨ℓ,a,b,hab,hb,hf,_,hc⟩ := hA hd
    rcases hab.eq_or_lt with he | hlt
    · subst a
      refine ⟨1,one_pos,?_⟩
      intro z _ hz lo hi hl _ _
      have hne : (fiber A.vertical (-z.val +ᵥ A.C) 0).Nonempty := by
        refine ⟨0,?_⟩
        change ((0 : A.S).val + (0 : A.vertical).val) ∈ -z.val +ᵥ A.C
        rw [Submodule.coe_zero,Submodule.coe_zero,add_zero]
        exact interior_subset (origin_inside hz)
      have hpos := (hc.move z).nonneg hne
      rw [inner_zero_right,add_zero] at hpos
      left
      apply retract_level ℓ (hf.move z) (hc.move z)
      exact sub_nonpos.mpr (le_mul_of_one_le_left hpos (by linarith))
    · have hden : 0 < b + ‖ℓ‖ := by positivity
      refine ⟨(a-b)/(b+‖ℓ‖),div_pos (sub_pos.mpr hlt) hden,?_⟩
      intro z hz _ lo hi hl hg hs
      have hu : ⟪ℓ,z⟫ ≤ ‖ℓ‖ :=
        (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hz.le)
      have hη (t : ℝ) (ht : 0 < t) (ht' : t ≤ hi) :
          0 < (a + ⟪ℓ,z⟫) - (1+t)*(b + ⟪ℓ,z⟫) := by
        have h₁ := (mul_le_mul_of_nonneg_left (add_le_add_right hu b) ht.le).trans
          (mul_le_mul_of_nonneg_right ht' hden.le)
        linarith only [h₁,(lt_div_iff₀ hden).mp hs]
      exact LevelRetraction.positive hd (hf.move z) (hc.move z) (hη lo hl hg.le)
        (hη hi (hl.trans hg) le_rfl)
  · exact ⟨1,one_pos,fun _ _ _ _ _ _ _ _ => LevelRetraction.full hd⟩

end Configuration
end Dar
