module

public import Dar.PrismTruncation
public import Dar.Deletion

@[expose] public section

/-!
# Every exposed face meets both families of contact planes

Suppose one family is absent. In coordinates along the exposing normal
the deletion lemma supplies a horizontal cut of the second body. Its
volume loss is positive, and the maximum intersection volume decreases
by at least that amount. The two-piece comparison for a minimizing pair
rules out such a cut.
-/

open MeasureTheory Set
open scoped Pointwise RealInnerProductSpace

namespace Dar.Prism
open Competitor Division

variable {j n : ℕ} {w : ℝ}

private theorem contact_of_minimum {K L C : ConvexBody (E (j+1))}
    {μ ν : Measure (U (j+1))} {P : Bodies (j+1)} (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w (j+1) P)
    (hc : Contacts K L C μ ν)
    (hi : (C : Set (E (j+1))) = (K : Set (E (j+1))) ∩ (L : Set (E (j+1))))
    (hv : volume.real (K : Set (E (j+1))) * volume.real (L : Set (E (j+1))) = P.volumes.prodVol)
    (hs : volume.real (↑(K+L) : Set (E (j+1))) = P.volumes.sumVol)
    (hl : 1 < volume.real (L : Set (E (j+1)))) (u : U (j+1)) : FaceContact C K μ u := by
  by_contra hfail
  obtain ⟨c,t,ht,ht',hc',hbound⟩ := deletion (Nat.succ_pos j) hc hi hfail
  obtain ⟨e,he,hfirst⟩ := coordinates u
  let X := e '' (K : Set (E (j+1)))
  let Y := e '' (L : Set (E (j+1)))
  have hvol (S : Set (E (j+1))) : volume.real (e '' S) = volume.real S := by
    have h := he.measure_preimage_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding (e '' S)
    rw [Set.preimage_image_eq _ e.injective] at h
    exact congrArg ENNReal.toReal h.symm
  have hmi {S : Set (E (j+1))} (hs : 0 ∈ interior S) :
      (interior (e '' S)).Nonempty := by
    change (interior (e.toHomeomorph '' S)).Nonempty
    rw [← e.toHomeomorph.image_interior]
    exact ⟨_,0,hs,rfl⟩
  have hint := hc.inside
  rw [hi, interior_inter] at hint
  have hcut : below Y c = e '' low L u c := by
    ext y
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hs⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      change ⟪x,u.1⟫ ≤ c
      rw [← hfirst]
      exact hs
    · rintro ⟨x, ⟨hx,hs⟩, rfl⟩
      refine ⟨mem_image_of_mem _ hx, ?_⟩
      change (e x).1 ≤ c
      rw [hfirst]
      exact hs
  refine no_deletion hw hw' hp (X := X) (Y := Y) (K.isCompact.image e.continuous)
    (L.isCompact.image e.continuous) (K.convex.linear_image e.toLinearEquiv.toLinearMap)
    (L.convex.linear_image e.toLinearEquiv.toLinearMap) (hmi hint.1) (hmi hint.2)
    ?_ ?_ ?_ (c := c) ht ht' ?_ ?_
  · rw [show volume.real X = _ from hvol (K : Set (E (j+1))),
      show volume.real Y = _ from hvol (L : Set (E (j+1)))]
    exact hv
  · unfold X Y
    rw [← image_add e, hvol, ← ConvexBody.coe_add]
    exact hs
  · rw [show volume.real Y = _ from hvol (L : Set (E (j+1)))]
    exact hl
  · rw [F, hcut, hvol, show volume.real Y = _ from hvol (L : Set (E (j+1)))]
    exact hc'
  · intro z
    have he' : z +ᵥ (e '' low L u c) = e '' (e.symm z +ᵥ low L u c) := by
      change (z + ·) '' (e '' low L u c) = e '' ((e.symm z + ·) '' low L u c)
      rw [image_image, image_image]
      simp only [map_add, ContinuousLinearEquiv.apply_symm_apply]
    unfold X
    rw [hcut, he', ← image_inter e.injective, hvol]
    exact hbound (e.symm z)

/-- In every direction the exposed face of C contains a point incident
with a supporting plane from the first contact measure and a point
incident with one from the second. The two points may differ. -/
theorem all_faces_contact {K L C : ConvexBody (E n)} {μ ν : Measure (U n)} {P : Bodies n}
    (hn : 0 < n) (hw : 1/2 < w) (hw' : w < 1) (hp : (model.data w).Minimizer w n P)
    (hd : (model.data w).D n < 1) (pos : Position P K L C) (hc : Contacts K L C μ ν)
    (u : U n) : FaceContact C K μ u ∧ FaceContact C L ν u := by
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ j =>
    obtain ⟨hK,hL⟩ := pos.strict_volumes hn model hw hw' hp hd
    rw [← pos.left] at hK
    rw [← pos.right] at hL
    constructor
    · exact contact_of_minimum hw hw' hp hc pos.inter (by rw [pos.left, pos.right]; rfl) pos.sum hL u
    · exact contact_of_minimum hw hw' hp hc.symm (pos.inter.trans (inter_comm _ _))
        (by rw [pos.left, pos.right, mul_comm]; rfl) (by rw [add_comm L K]; exact pos.sum) hK u

end Dar.Prism
