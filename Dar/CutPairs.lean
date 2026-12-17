module

public import Dar.Quantile
public import Dar.Stationarity
public import TauCeti.Analysis.Convex.Measure

@[expose] public section

/-!
# Equal-fraction competitors

Cut the two summands in the same direction, at heights chosen separately
so that both upper caps have the prescribed fraction of the old volume.
Each pair of caps has its own maximizing translation. Its Minkowski sum
lies on one side of the plane at the sum of the two heights.
-/

open MeasureTheory Set
open scoped Pointwise RealInnerProductSpace

namespace Dar
open Competitor

variable {n : ℕ} {P : Bodies n} {K L C : ConvexBody (E n)}

theorem Competitor.Position.left_nonempty (h : Position P K L C) :
    (interior (K : Set (E n))).Nonempty := by
  have hi := h.inside
  rw [h.inter, interior_inter] at hi
  exact ⟨0, hi.1⟩

theorem Competitor.Position.right_nonempty (h : Position P K L C) :
    (interior (L : Set (E n))).Nonempty := by
  have hi := h.inside
  rw [h.inter, interior_inter] at hi
  exact ⟨0, hi.2⟩

/-- The Euclidean realization of one competitor and a maximizing overlap.
The product-coordinate pair Q is retained for comparison with the infimum. -/
structure CutPiece (h : Position P K L C) (u : U n) (p : Ioo (0 : ℝ) 1) where
  Q : Bodies n
  X : ConvexBody (E n)
  Y : ConvexBody (E n)
  Z : ConvexBody (E n)
  z : E n
  left : X = capBody h.left_nonempty u p
  right : Y = capBody h.right_nonempty u p
  inter : (Z : Set (E n)) = (X : Set (E n)) ∩ (z +ᵥ (Y : Set (E n)))
  inside : (interior (Z : Set (E n))).Nonempty
  volume : MeasureTheory.volume.real (Z : Set (E n)) = Q.M
  maximum : ∀ v : E n,
    MeasureTheory.volume.real ((X : Set (E n)) ∩ (v +ᵥ (Y : Set (E n)))) ≤ Q.M
  volX : MeasureTheory.volume.real (X : Set (E n)) = p.val * MeasureTheory.volume.real P.K
  volY : MeasureTheory.volume.real (Y : Set (E n)) = p.val * MeasureTheory.volume.real P.L
  prod : Q.volumes.prodVol = p.val ^ 2 * P.volumes.prodVol
  sum : Q.volumes.sumVol = MeasureTheory.volume.real (↑(X + Y) : Set (E n))

/-- Choose a maximizer only after taking the two caps. -/
noncomputable def cutPiece (h : Position P K L C) (u : U n) (p : Ioo (0 : ℝ) 1) :
    CutPiece h u p := by
  let X := capBody h.left_nonempty u p
  let Y := capBody h.right_nonempty u p
  let e : E n ≃L[ℝ] Space n := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  have hv (S : Set (E n)) : volume.real (e '' S) = volume.real S := by
    have he : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin n)
    have ha := he.measure_preimage_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding (e '' S)
    rw [Set.preimage_image_eq _ e.injective] at ha
    exact congrArg ENNReal.toReal ha.symm
  have hi (S : Set (E n)) (hiS : (interior S).Nonempty) : (interior (e '' S)).Nonempty := by
    change (interior (e.toHomeomorph '' S)).Nonempty
    rw [← e.toHomeomorph.image_interior]
    exact hiS.image _
  let Q := Bodies.ofSets (e '' (X : Set (E n))) (e '' (Y : Set (E n)))
    (X.isCompact.image e.continuous) (Y.isCompact.image e.continuous)
    (X.convex.linear_image e.toLinearEquiv.toLinearMap)
    (Y.convex.linear_image e.toLinearEquiv.toLinearMap)
    (hi _ (interior_capBody h.left_nonempty u p)) (hi _ (interior_capBody h.right_nonempty u p))
  let R (v : E n) := (X : Set (E n)) ∩ (v +ᵥ (Y : Set (E n)))
  have hr (v : E n) : volume.real (R v) = volume.real (Q.K ∩ shift (e v) Q.L) := by
    have he : e '' R v = Q.K ∩ shift (e v) Q.L := by
      unfold R
      rw [Set.image_inter e.injective]
      change e '' (X : Set (E n)) ∩ e '' ((v + ·) '' (Y : Set (E n))) =
        e '' (X : Set (E n)) ∩ ((e v + ·) '' (e '' (Y : Set (E n))))
      rw [image_image, image_image]
      simp only [map_add]
    rw [← he, hv]
  let z := e.symm Q.maximum.1.choose
  have hm : volume.real (R z) = Q.M := by
    rw [hr, show e z = Q.maximum.1.choose from e.apply_symm_apply _]
    exact Q.maximum.1.choose_spec
  have hc : Convex ℝ (R z) := X.convex.inter (Y.convex.vadd z)
  have hz : (interior (R z)).Nonempty := by
    refine Set.nonempty_iff_ne_empty.mpr fun he => ?_
    have hn : volume (R z) = 0 := hc.addHaar_eq_zero_iff_interior_eq_empty.mpr he
    exact Q.posM.ne' (by simpa [Measure.real, hn] using hm.symm)
  let Z : ConvexBody (E n) := ⟨R z, hc,
    X.isCompact.inter_right (Y.isCompact.vadd z).isClosed, hz.mono interior_subset⟩
  have hx : volume.real (X : Set (E n)) = p.val * volume.real P.K := by
    unfold X
    rw [volume_capBody, h.left]
  have hy : volume.real (Y : Set (E n)) = p.val * volume.real P.L := by
    unfold Y
    rw [volume_capBody, h.right]
  refine ⟨Q, X, Y, Z, z, rfl, rfl, rfl, hz, hm, ?_, hx, hy, ?_, ?_⟩
  · intro v
    exact (hr v).trans_le (Q.maximum.2 ⟨e v, rfl⟩)
  · change volume.real (e '' (X : Set (E n))) * volume.real (e '' (Y : Set (E n))) =
      p.val ^ 2 * (volume.real P.K * volume.real P.L)
    rw [hv, hv, hx, hy]
    ring
  · change volume.real (e '' (X : Set (E n)) + e '' (Y : Set (E n))) = _
    rw [← Set.image_add, hv, ConvexBody.coe_add]


/-- The bottom support of an upper cap is attained on the cutting plane. -/
theorem h_capBody_neg (hC : (interior (C : Set (E n))).Nonempty)
    (u : U n) (p : Ioo (0 : ℝ) 1) :
    h (capBody hC u p) (-u) = -capHeight hC u p := by
  have hu : (-u).val = -u.val := rfl
  apply le_antisymm
  · apply ConvexBody.innerSupportFun_le_iff.mpr
    intro x hx
    rw [hu, inner_neg_right]
    exact neg_le_neg hx.2
  · obtain ⟨a,ha,he⟩ := C.exists_mem_inner_eq_innerSupportFun (-u).val
    obtain ⟨b,hb,hf⟩ := C.exists_mem_inner_eq_innerSupportFun u.val
    have hl : ⟪a,u.val⟫ < capHeight hC u p := by
      rw [hu, inner_neg_right] at he
      have hx := (capHeight_bounds hC u p).1
      unfold h at hx
      rw [hu, ← he, neg_neg] at hx
      exact hx
    have hr : capHeight hC u p < ⟪b,u.val⟫ := by rw [hf]; exact (capHeight_bounds hC u p).2
    have hg : Continuous (fun x : E n => ⟪x,u.val⟫) := by fun_prop
    obtain ⟨x, hx, ht⟩ := C.convex.isPreconnected.intermediate_value ha hb hg.continuousOn
      (show capHeight hC u p ∈ Icc ⟪a,u.val⟫ ⟪b,u.val⟫ from ⟨hl.le,hr.le⟩)
    have hx' : x ∈ capBody hC u p := ⟨hx, ht.ge⟩
    have hle := ConvexBody.inner_le_innerSupportFun (-u).val hx'
    change ⟪x,u.val⟫ = capHeight hC u p at ht
    rw [hu, inner_neg_right, ht] at hle
    exact hle

namespace CutPiece

variable {h : Position P K L C} {u : U n} {p : Ioo (0 : ℝ) 1}

/-- A sum of upper caps is contained in the corresponding cap of the sum. -/
theorem sum_subset (A : CutPiece h u p) :
    (↑(A.X + A.Y) : Set (E n)) ⊆
      capSet (K + L) u (capHeight h.left_nonempty u p + capHeight h.right_nonempty u p) := by
  rw [A.left, A.right, ConvexBody.coe_add, coe_capBody, coe_capBody]
  rintro _ ⟨x,hx,y,hy,rfl⟩
  refine ⟨?_, ?_⟩
  · change x + y ∈ (↑(K + L) : Set (E n))
    rw [ConvexBody.coe_add]
    exact Set.add_mem_add hx.1 hy.1
  · rw [inner_add_left]
    exact add_le_add hx.2 hy.2

theorem sum_cap_le (A : CutPiece h u p) :
    A.Q.volumes.sumVol ≤ MeasureTheory.volume.real (capSet (K + L) u
      (capHeight h.left_nonempty u p + capHeight h.right_nonempty u p)) := by
  rw [A.sum]
  exact measureReal_mono A.sum_subset (isCompact_capSet _ _ _).measure_lt_top.ne

/-- The two sums occupy opposite sides of one cutting plane. -/
theorem sum_le (A : CutPiece h u p)
    (B : CutPiece h (-u) ⟨1 - p.val, Ioo.one_sub_mem p.property⟩) :
    A.Q.volumes.sumVol + B.Q.volumes.sumVol ≤ P.volumes.sumVol := by
  have hb := B.sum_cap_le
  rw [capHeight_neg, capHeight_neg, ← neg_add] at hb
  exact (add_le_add A.sum_cap_le hb).trans_eq ((volume_capSet_add_neg (K + L) u _).trans h.sum)

end CutPiece

end Dar
