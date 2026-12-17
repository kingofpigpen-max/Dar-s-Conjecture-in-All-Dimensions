module

public import Dar.Model
public import Dar.ProjectedPair

@[expose] public section

/-!
# The projection estimate in Proposition 1.9

This estimate requires only a strict drop in the infimum and a normalized
minimizer. It does not use the construction of cuts or the cap argument.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar
open Competitor

variable {j : ℕ} {w : ℝ} {P : Bodies (j+1)} {K L C : ConvexBody (E (j+1))}

theorem projection_pair (pos : Position P K L C) (x : E (j+1)) (hx : ‖x‖ = 1) :
    ∃ (Q : Bodies j) (F : E (j+1) →L[ℝ] Space j), F x = 0 ∧
      Q.K = F '' (K : Set (E (j+1))) ∧ Q.L = F '' (L : Set (E (j+1))) ∧
      volume.real Q.K = K.projVol (orthHyperplaneProj hx) ∧
      volume.real Q.L = L.projVol (orthHyperplaneProj hx) ∧
      AreaPair j P Q (C.projVol (orthHyperplaneProj hx)) := by
  obtain ⟨Q,hk,hl,hs,_,F,hx',hF,hF'⟩ := exists_projected_pair K L C pos.inside pos.inter x hx
  have hi := pos.inside
  rw [pos.inter, interior_inter] at hi
  have hsum : (0 : E (j+1)) ∈ interior (↑(K+L) : Set (E (j+1))) := by
    rw [ConvexBody.coe_add]
    exact (interior_maximal (add_subset_add interior_subset interior_subset)
      isOpen_interior.add_right) ⟨0, hi.1, 0, hi.2, zero_add _⟩
  exact ⟨Q,F,hx',hF,hF',hk,hl,K,L,C,_,pos,Test.halfCosine x,
    hk.trans (projVol_eq_integral K hi.1 hx), hl.trans (projVol_eq_integral L hi.2 hx),
    hs.trans (projVol_eq_integral (K+L) hsum hx), projVol_eq_integral C pos.inside hx⟩

theorem projection_bound (hw : 1/2 < w) (hw' : w < 1) (hj : 2 ≤ j)
    (hd : (model.data w).D (j+1) < (model.data w).D j)
    (hp : (model.data w).Minimizer w (j+1) P)
    (pos : Position P K L C) (x : E (j+1)) (hx : ‖x‖ = 1) :
    ∃ (Q : Bodies j) (F : E (j+1) →L[ℝ] Space j), F x = 0 ∧
      Q.K = F '' (K : Set (E (j+1))) ∧ Q.L = F '' (L : Set (E (j+1))) ∧
      volume.real Q.K = K.projVol (orthHyperplaneProj hx) ∧
      volume.real Q.L = L.projVol (orthHyperplaneProj hx) ∧
      C.projVol (orthHyperplaneProj hx) ≤
        ((model.data w).D (j+1) / (model.data w).D j) ^ (1 / (2*w-1)) * Q.M := by
  obtain ⟨Q,F,hF,hk,hl,ha,hb,hq⟩ := projection_pair pos x hx
  exact ⟨Q,F,hF,hk,hl,ha,hb,area_slice_bound hw hw' hj hd P hp Q _ hq⟩

end Dar
