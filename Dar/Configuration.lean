module

public import Dar.SelectionMinimum
public import Dar.WidthRigidity
public import Dar.Hemisphere
public import Dar.Normals
public import Dar.Cylinder

@[expose] public section

/-!
# The sphere map at a selected minimum

In a dimension in which the constant drops, the least contact rank
is at least two. Minimizing the sum of the three widths supplies the
sphere and the actual map whose degree enters the index calculation.
-/

open MeasureTheory Set ConvexBody Metric
open scoped Pointwise RealInnerProductSpace

namespace Dar
open Competitor Selection Cut

/-- A minimizing pair, the optimizing operator, and its contact data. -/
structure Configuration (w : ℝ) (j r : ℕ) where
  P : Bodies (j+1)
  K : ConvexBody (E (j+1))
  L : ConvexBody (E (j+1))
  C : ConvexBody (E (j+1))
  T : E (j+1) →L[ℝ] E r
  μ : Measure (U (j+1))
  ν : Measure (U (j+1))
  selected : Selected w P K L C T
  contacts : Contacts K L C μ ν
  span : Submodule.span ℝ (Subtype.val '' μ.support) = (LinearMap.ker T.toLinearMap)ᗮ
  rank : Module.finrank ℝ (LinearMap.ker T.toLinearMap)ᗮ = r
  large : 2 ≤ r
  dim : 2 ≤ j
  lower : 1/2 < w
  upper : w < 1
  drop : (model.data w).D (j+1) < 1
  least : ∀ Q, (model.data w).Minimizer w (j+1) Q → r ≤ contactRank (j+1) Q

variable {j r : ℕ} {w : ℝ} {P : Bodies (j+1)}

theorem configuration_of_high (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).HighMinimizer w contactRank j P) :
    Nonempty (Configuration w j (contactRank (j+1) P)) := by
  obtain ⟨Q,K,L,C,T,h⟩ := exists_selected hw hw' hp rfl
  obtain ⟨μ,ν,hc,_⟩ := h.position.contacts (Nat.succ_pos j)
  obtain ⟨hs,_,hr,_⟩ := admissible_rank hw hw' hp rfl h.minimum h.position hc h.admissible
  exact ⟨Q,K,L,C,T,μ,ν,h,hc,hs,hr,hp.2.2.2.2,hp.1,hw,hw',hp.2.1,hp.2.2.2.1⟩

namespace Configuration

variable (A : Configuration w j r)

noncomputable abbrev S := (LinearMap.ker A.T.toLinearMap)ᗮ

instance measureFinite : IsFiniteMeasure A.μ := A.contacts.finite

instance dimPositive : Nontrivial A.S :=
  Module.finrank_pos_iff.mp (A.rank.symm ▸ (show 0 < r from Nat.lt_of_lt_of_le (by decide) A.large))

theorem dominated : A.μ ≤ areaMeasure j A.C := by
  have h := A.contacts.split
  rw [area,Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure (Nat.succ_pos j) A.C A.contacts.inside,
    Nat.succ_sub_one] at h
  exact (Measure.le_add_right le_rfl).trans_eq h.symm

theorem nonzero (u : U (j+1)) (hu : u.val ∈ A.S) (p : Ioo (0 : ℝ) 1) :
    V ⟨0,A.contacts.inside⟩ A.μ u p ≠ 0 :=
  A.selected.nonzero (Nat.le_succ_of_le A.dim) A.lower A.upper A.drop A.contacts u hu p

noncomputable def G (p : Ioo (0 : ℝ) 1) : C(sphere (0 : A.S) 1, sphere (0 : A.S) 1) :=
  capG ⟨0,A.contacts.inside⟩ A.dominated A.span A.nonzero p

theorem degree_odd (p : Ioo (0 : ℝ) 1) : Odd (A.G p).sphereDegree :=
  capG_degree_odd ⟨0,A.contacts.inside⟩ A.dominated A.span A.nonzero A.contacts.symm.balance p

theorem degree_eq (p q : Ioo (0 : ℝ) 1) : (A.G p).sphereDegree = (A.G q).sphereDegree :=
  (capG_homotopic ⟨0,A.contacts.inside⟩ A.dominated A.span A.nonzero p q).sphereDegree_eq

theorem connected :
    ∃ b : ℝ, 1 < b ∧ ∀ β ∈ Ico 1 b,
      IsConnected {u | β * h A.C u < h A.K u} ∧ IsConnected {u | h A.K u ≤ β * h A.C u} ∧
      IsConnected {u | β * h A.C u < h A.L u} ∧ IsConnected {u | h A.L u ≤ β * h A.C u} :=
  A.selected.position.connected_normals (le_trans (by decide) A.dim) A.lower A.upper
    A.selected.minimum A.drop

end Configuration
end Dar
