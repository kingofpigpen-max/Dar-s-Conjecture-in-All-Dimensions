module

public import Dar.AreaComparison
public import Dar.FacetAtom
public import Dar.FacetCoordinates

@[expose] public section

/-!
# The facet estimate in Proposition 1.9

Surface area comparison transfers positivity from an exposed face
of the intersection to both corresponding faces. We then use the
volume inequality in their common hyperplane.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise ENNReal

namespace Dar
open Competitor

variable {j : ℕ} {w : ℝ} {P : Bodies (j+1)} {K L C : ConvexBody (E (j+1))}

/-- At a normalized minimum every atom of the intersection is an atom
of both surface area measures, without assuming a strict drop. -/
theorem facet_atoms_pos (hw : 1/2 < w) (hw' : w < 1) (hj : 1 ≤ j)
    (hp : (model.data w).Minimizer w (j+1) P)
    (pos : Position P K L C) (v : U (j+1)) (hc : 0 < (area C).real {v}) :
    0 < (area K).real {v} ∧ 0 < (area L).real {v} := by
  have positive (X : ConvexBody (E (j+1))) {a : ℝ}
      (ha : area C ≤ ENNReal.ofReal a • area X) : 0 < (area X).real {v} := by
    have : IsFiniteMeasure (area X) := Convex.isFiniteMeasure_lpSurfaceAreaMeasure 1 X
    have hm := ha {v}
    rw [smul_apply, smul_eq_mul] at hm
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top (area X) {v})) hm
    rw [ENNReal.toReal_mul] at h
    exact pos_of_mul_pos_right (hc.trans_le h) ENNReal.toReal_nonneg
  obtain ⟨hk,hl⟩ := pos.area_comparison hj hw hw' hp
  exact ⟨positive K hk, positive L hl⟩

/-- Facets persist on both bodies even if the minimum equals one. -/
theorem facets_pos (hw : 1/2 < w) (hw' : w < 1) (hj : 1 ≤ j)
    (hp : (model.data w).Minimizer w (j+1) P)
    (pos : Position P K L C) (v : U (j+1)) (hc : 0 < μHE[j].real (exposed C v)) :
    0 < μHE[j].real (exposed K v) ∧ 0 < μHE[j].real (exposed L v) := by
  have hn : 2 ≤ j+1 := by omega
  have hi := pos.inside
  rw [pos.inter, interior_inter] at hi
  obtain ⟨hk,hl⟩ := facet_atoms_pos hw hw' hj hp pos v
    (hc.trans_eq (facet_atom_origin hn pos.inside v).symm)
  exact ⟨hk.trans_eq (facet_atom_origin hn hi.1 v),
    hl.trans_eq (facet_atom_origin hn hi.2 v)⟩

/-- Each facet of a maximizing intersection gives two parallel facets.
Their maximum overlap is computed after their simultaneous projection
in volume-preserving hyperplane coordinates. -/
theorem facet_bound (hw : 1/2 < w) (hw' : w < 1) (hj : 2 ≤ j)
    (hd : (model.data w).D (j+1) < (model.data w).D j)
    (hp : (model.data w).Minimizer w (j+1) P)
    (pos : Position P K L C) (v : U (j+1)) (hc : 0 < μHE[j].real (exposed C v)) :
    0 < μHE[j].real (exposed K v) ∧ 0 < μHE[j].real (exposed L v) ∧
    ∃ (Q : Bodies j) (F : E (j+1) →L[ℝ] Space j), F v.val = 0 ∧
      Q.K = F '' exposed K v ∧ Q.L = F '' exposed L v ∧
      (∀ X : ConvexBody (E (j+1)), volume.real (F '' exposed X v) = μHE[j].real (exposed X v)) ∧
      μHE[j].real (exposed C v) ≤
        ((model.data w).D (j+1) / (model.data w).D j) ^ (1 / (2*w-1)) * Q.M := by
  have hj' : 1 ≤ j := by omega
  obtain ⟨hk,hl⟩ := facets_pos hw hw' hj' hp pos v hc
  obtain ⟨Q,F,hk',hl',ha,hb,hs,hvol,hF⟩ := facet_coordinates K L v hk hl
  exact ⟨hk,hl,Q,F,hF,hk',hl',hvol,
    area_slice_bound hw hw' hj hd P hp Q _ (facet_pair hj' pos v ha hb hs)⟩

end Dar
