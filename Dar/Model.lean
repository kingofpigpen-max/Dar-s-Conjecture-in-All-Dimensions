module

public import Dar.Conclusion
public import Dar.Centered
public import Dar.Projection
public import Dar.Stationarity
public import Dar.StrongStability

@[expose] public section

/-!
# A geometric instance of the induction

The rank is the least positive dimension of the span of either contact
support among all centered positions. A test records the four volumes
read from a common direction or, more generally, a nonnegative continuous
function. No variational equation is part of the definition.
-/

open MeasureTheory Set
open scoped Pointwise RealInnerProductSpace

namespace Dar
open Competitor

variable {n j : ℕ} {w : ℝ}

theorem Bodies.position (P : Bodies n) (hn : 1 ≤ n) (hm : P.M = 1) :
    ∃ K L C : ConvexBody (E n), Position P K L C := by
  obtain ⟨a,b,K,L,C,hk,hl,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := P.centered_translates hn hm
  exact ⟨K,L,C,⟨a,b,hk,hl⟩,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

/-- The dimension of the real span of the support of a spherical measure. -/
noncomputable def contactDimension (μ : Measure (U n)) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (Subtype.val '' μ.support))

def HasContactDimension (P : Bodies n) (r : ℕ) : Prop :=
  ∃ (K L C : ConvexBody (E n)) (μ ν : Measure (U n)), Position P K L C ∧
    Contacts K L C μ ν ∧ Contacts L K C ν μ ∧
    (contactDimension μ = r ∨ contactDimension ν = r)

theorem ranks (P : Bodies n) :
    ∃ r, 1 ≤ r ∧ (HasContactDimension P r ∨ r = n+1) :=
  ⟨n+1, Nat.succ_pos n, Or.inr rfl⟩

/-- The fallback value n+1 allows a total definition on pairs that have
not been rescaled to maximum intersection one. -/
noncomputable def contactRank (n : ℕ) (P : Bodies n) : ℕ := by
  classical
  exact Nat.find (ranks P)

theorem contactRank_pos (P : Bodies n) : 1 ≤ contactRank n P := by
  classical
  exact (Nat.find_spec (ranks P)).1

theorem contactRank_le (P : Bodies n) {r : ℕ} (hr : 1 ≤ r)
    (h : HasContactDimension P r) : contactRank n P ≤ r := by
  classical
  exact Nat.find_min' (ranks P) ⟨hr, Or.inl h⟩

theorem contactRank_one (P : Bodies n) (hn : 0 < n) :
    contactRank n P = 1 ↔ HasContactDimension P 1 := by
  classical
  refine ⟨fun h => ?_, fun h => (contactRank_le P le_rfl h).antisymm (contactRank_pos P)⟩
  have hr : HasContactDimension P (contactRank n P) ∨ contactRank n P = n+1 :=
    (Nat.find_spec (ranks P)).2
  rw [h] at hr
  exact hr.resolve_right (by omega)

/-- One test on four actual Euclidean bodies. The lower-dimensional
pair Q is a pair of convex bodies in product coordinates. -/
def AreaPair (j : ℕ) (P : Bodies (j+1)) (Q : Bodies j) (H : ℝ) : Prop :=
  ∃ (K L C : ConvexBody (E (j+1))) (f : U (j+1) → ℝ), Position P K L C ∧ Test f ∧
    volume.real Q.K = (∫ u, f u ∂area K) ∧ volume.real Q.L = (∫ u, f u ∂area L) ∧
    Q.volumes.sumVol = (∫ u, f u ∂area (K+L)) ∧ H = (∫ u, f u ∂area C)

def model : Geometry where
  line _ P := HasContactDimension P 1
  sectionPair := AreaPair

theorem area_tests (w : ℝ) : model.SectionTests w := by
  intro j _ _ P _ Q H h
  obtain ⟨K,L,C,f,pos,hf,hk,hl,hs,hh⟩ := (show AreaPair j P Q H from h)
  obtain ⟨μ,ν,hμ,hν⟩ := pos.contacts (Nat.succ_pos j)
  have := hμ.finite
  have := hν.finite
  rw [hk, hl, hs, hh]
  refine ⟨_, _, integral_nonneg hf.nonneg, integral_nonneg hf.nonneg, ?_,
    pos.variations (Nat.succ_pos j) hμ hν hf⟩
  rw [hμ.split, integral_add_measure (hf.integrable μ) (hf.integrable ν)]

theorem area_slice_bound (hw : 1/2 < w) (hw' : w < 1) (hj : 2 ≤ j)
    (hd : (model.data w).D (j+1) < (model.data w).D j) :
    (model.data w).SliceBound w j
      (((model.data w).D (j+1) / (model.data w).D j) ^ (1 / (2*w-1))) :=
  (model.data w).slice_bound_of_drop hw hw' (model.best hw hw' (model.products w hw hw'))
    (model.scalar_of_contacts hw hw' (model.variation_of_tests hw hw' (area_tests w))) hj
    (hd.trans_le (model.best_bounds hw hw' (show 1 ≤ j by omega)).2.2) hd

/-- Reading the masses of the four atoms requires no regularity of the boundaries. -/
theorem atom_pair {P : Bodies (j+1)} {Q : Bodies j} {K L C : ConvexBody (E (j+1))}
    (pos : Position P K L C) (v : U (j+1))
    (hk : volume.real Q.K = (area K).real {v}) (hl : volume.real Q.L = (area L).real {v})
    (hs : Q.volumes.sumVol = (area (K+L)).real {v}) :
    AreaPair j P Q ((area C).real {v}) := by
  refine ⟨K,L,C,_,pos,Test.singleton v, ?_⟩
  simpa only [Test.singleton_integral, and_true] using
    (show volume.real Q.K = (area K).real {v} ∧ volume.real Q.L = (area L).real {v} ∧
      Q.volumes.sumVol = (area (K+L)).real {v} from ⟨hk,hl,hs⟩)

end Dar
