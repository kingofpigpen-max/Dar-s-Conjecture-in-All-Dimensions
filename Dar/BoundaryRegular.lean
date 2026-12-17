module

public import Dar.BoundaryShares
public import Dar.PerturbedUnique

@[expose] public section

/-!
# Regularized pairs in the selected maximum position
-/

open MeasureTheory Set Metric ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary
open Competitor Cut Perturbed

variable {n : ℕ} {K L C : ConvexBody (E n)} {F G : U n × E n → ℝ}
    {μ ν : Measure (U n)}

variable [NeZero n] {ρ ξ : Measure (U n × E n)}

variable {K₀ L₀ : ConvexBody (E n)} {w ε : ℝ}

structure RegularPair (w ε : ℝ) (K₀ L₀ : ConvexBody (E n)) where
  K : ConvexBody (E n)
  L : ConvexBody (E n)
  C : ConvexBody (E n)
  ρ : Measure (U n × E n)
  ξ : Measure (U n × E n)
  minimum : Minimizer w ε K₀ L₀ K L
  inter : (C : Set (E n)) = (K : Set (E n)) ∩ L
  contacts : Contacts K L C (ρ.map Prod.fst) (ξ.map Prod.fst)
  split : joint C = ρ + ξ
  test : BoundaryBound w ε K₀ L₀ K L ρ ξ 0

omit [NeZero n] in
theorem contact_exists (hn : 2 ≤ n) (hm : Normalized K L)
    (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (hc : (0 : E n) ∈ interior (C : Set (E n))) :
    ∃ μ ν : Measure (U n), Contacts K L C μ ν := by
  have hv : volume.real (C : Set (E n)) = 1 := by rw [hi,hm.unit]
  obtain ⟨μ,ν,hs,_,hb,ha,hd⟩ := (maximum_iff_balanced_lp (by omega : 0 < n) K L C hi hc).mp
    (by rw [hv]; exact hm.maximum)
  exact ⟨μ,ν,hc,hv,hs,ha,hd,hb⟩

theorem regular_exists (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (h₀ : Normalized K₀ L₀) (hε : 0 < ε) : Nonempty (RegularPair w ε K₀ L₀) := by
  obtain ⟨X,Y,h⟩ := Perturbed.exists_minimizer hn hw hw' h₀ hε
  obtain ⟨a,ha⟩ := h.toNormalized.interior_inter_nonempty
  let K := -a +ᵥ X
  let L := -a +ᵥ Y
  have hi : (0 : E n) ∈ interior ((K : Set (E n)) ∩ L) := by
    unfold K L
    rw [coe_vadd,coe_vadd,← vadd_set_inter,interior_vadd]
    exact ⟨a,ha,neg_add_cancel a⟩
  let C : ConvexBody (E n) := ⟨(K : Set (E n)) ∩ L,K.convex.inter L.convex,
    K.isCompact.inter_right L.isClosed,⟨0,interior_subset hi⟩⟩
  have hm : Minimizer w ε K₀ L₀ K L := h.vadd (-a)
  obtain ⟨μ,ν,hc⟩ := contact_exists (C := C) hn hm.toNormalized rfl hi
  obtain ⟨ρ,ξ,hj,hρ,hξ⟩ := exists_shares hn hc
  obtain ⟨p,_,hm',hi',hb⟩ := boundary_inequality hn hw hw' hε.le hm rfl hc hj hρ hξ
  obtain ⟨μ',ν',hc'⟩ := contact_exists hn hm'.toNormalized hi' hi
  obtain ⟨h₁,h₂⟩ := hm.contacts_unique hn hw hw' hε.le hm' rfl hi' hc hc'
  refine ⟨⟨_,_,C,ρ,ξ,hm',hi',?_,hj,hb⟩⟩
  rw [hρ,hξ,h₁,h₂]
  exact hc'

end Dar.Boundary
