module

public import Dar.SchwarzIntersection
public import Dar.Transfer
public import Dar.Configuration
public import Dar.AffineFibers

@[expose] public section

/-!
# A selected pair with affine fiber radii

To preserve the selection constraint one does not need a formula
for the restriction of the area measure to a proper subsphere.
The estimate for intersections with a perturbed cylinder passes
through rearrangement by Fubini's theorem. Differentiating it at
the new minimizing pair gives the required constraint.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar
open Competitor Selection Schwarz

namespace Schwarz

variable {n r : ℕ} {K L C : ConvexBody (E n)} {P : Bodies n} {w : ℝ}
variable {μ ν : Measure (U n)} {T : E n →L[ℝ] E r} {W : Submodule ℝ (E n)}

theorem round_symBody (hdim : 0 < Module.finrank ℝ W) (X : ConvexBody (E n)) :
    HasRoundFibers W (symBody hdim X) (fiberRadius W X) := by
  rintro x ⟨y,hy⟩
  exact fiber_symBody hdim X x ((mem_symBody hdim X x y).mp hy).1

theorem selected_symBody (sel : Selected w P K L C T) (hn : 2 ≤ n)
    (hw : 1/2 < w) (hw' : w < 1) (hc : Contacts K L C μ ν)
    (hdim : 0 < Module.finrank ℝ (LinearMap.ker T.toLinearMap)) :
    ∃ Q, Selected w Q (symBody hdim K) (symBody hdim L) (symBody hdim C) T := by
  have := hc.finite
  have hf := (sel.position.admissible_iff (by omega) hw hw' sel.minimum hc T).1.mp sel.admissible
  have hcy := (sel.position.cylinder hn hc T hf.support).1
  have hck : C ≤ K := sel.position.inter.subset.trans inter_subset_left
  have hi := sym_inter hdim hcy (symBody_mono hdim hck) (image_symBody T hdim K)
  have hs := (measureReal_mono (symBody_add_le hdim K L)
    (symBody hdim (K+L)).isCompact.measure_lt_top.ne).trans_eq (volume_symBody hdim (K+L))
  have he := equisectional_symBody hdim
  obtain ⟨Q,hq,pos⟩ := rearrange sel hn hw hw' hc (image_symBody T hdim K).symm
    (he K) (he L) (he C) hi (zero_mem_interior_symBody hdim sel.position.inside) hs
  exact ⟨Q,sel.transfer hn hw hw' hc pos hq (image_symBody T hdim K).symm
    (image_symBody T hdim L).symm (image_symBody T hdim C).symm (he L).cylinder⟩

end Schwarz

namespace Configuration

variable {j r : ℕ} {w : ℝ} (A : Configuration w j r)

noncomputable abbrev vertical := LinearMap.ker A.T.toLinearMap

theorem rank_eq : r = contactRank (j+1) A.P := by
  refine le_antisymm (A.least A.P A.selected.minimum) ?_
  rw [A.selected.position.contactRank_eq_min (Nat.succ_pos j) model A.lower A.upper
    A.selected.minimum A.drop A.contacts]
  refine (min_le_left _ _).trans ?_
  rw [contactDimension,A.span,A.rank]

theorem high : (model.data w).HighMinimizer w contactRank j A.P :=
  ⟨A.dim,A.drop,A.selected.minimum,fun Q hq => A.rank_eq ▸ A.least Q hq,A.rank_eq ▸ A.large⟩

/-- The common linear part is understood on the orthogonal complement
of the kernel. If the kernel is zero there is no rearrangement. -/
def Affine : Prop :=
  0 < Module.finrank ℝ A.vertical →
    ∃ (ℓ : A.S) (a b : ℝ), b ≤ a ∧ 0 < b ∧
      HasRoundFibers A.vertical A.K (fun x => a + ⟪ℓ,x⟫) ∧
      HasRoundFibers A.vertical A.L (fun x => b + ⟪ℓ,x⟫) ∧
      HasRoundFibers A.vertical A.C (fun x => b + ⟪ℓ,x⟫)

theorem affine_of_round {f g c : A.S → ℝ} (hf : HasRoundFibers A.vertical A.K f)
    (hg : HasRoundFibers A.vertical A.L g) (hc : HasRoundFibers A.vertical A.C c) :
    A.Affine := by
  intro hdim
  have hn := Nat.le_succ_of_le A.dim
  have hs := A.selected.faces hn A.lower A.upper A.drop A.contacts A.span
    (A.large.trans A.rank.ge)
  have hμ := (A.selected.position.admissible_iff (Nat.succ_pos j) A.lower A.upper
    A.selected.minimum A.contacts A.T).1.mp A.selected.admissible
  have hcy := (A.selected.position.cylinder hn A.contacts A.T hμ.support).1
  have hck : A.C ≤ A.K := A.selected.position.inter.subset.trans inter_subset_left
  obtain ⟨ℓ,a,b,hab,hb,he,hf',hg'⟩ :=
    affine_fibers A.T rfl hdim hf hg hc hcy hck A.contacts.inside hs
  refine ⟨ℓ,a,b,hab,hb,?_,?_,?_⟩
  · intro x hx
    rw [hf x hx,he x hx]
  · intro x hx
    rw [hg x hx,hf' x hx]
  · intro x hx
    rw [hc x hx,hg' x hx]

include A in
/-- Lemma 5.2, with the same minimizing width and the same contact rank. -/
theorem exists_affine : ∃ B : Configuration w j r, B.Affine := by
  by_cases hd : 0 < Module.finrank ℝ A.vertical
  · obtain ⟨Q,sel⟩ := selected_symBody A.selected (Nat.le_succ_of_le A.dim)
      A.lower A.upper A.contacts hd
    obtain ⟨μ,ν,hc,_⟩ := sel.position.contacts (Nat.succ_pos j)
    obtain ⟨hs,_,hr,_⟩ := admissible_rank A.lower A.upper A.high A.rank_eq
      sel.minimum sel.position hc sel.admissible
    let B : Configuration w j r := ⟨Q,_,_,_,_,μ,ν,sel,hc,hs,hr,A.large,A.dim,A.lower,
      A.upper,A.drop,A.least⟩
    exact ⟨B,B.affine_of_round (round_symBody hd A.K) (round_symBody hd A.L) (round_symBody hd A.C)⟩
  · exact ⟨A,fun h => (hd h).elim⟩

end Configuration
end Dar
