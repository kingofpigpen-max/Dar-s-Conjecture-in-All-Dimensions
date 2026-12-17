module

public import Dar.Stationarity

@[expose] public section

/-!
# Returning from Euclidean to product coordinates

A normalized intersection in maximum position gives a pair in the
class defining the infimum. No additional translation is needed.
-/

open Set MeasureTheory
open scoped Pointwise

namespace Dar
open Competitor

variable {n : ℕ} {K L C : ConvexBody (E n)}

theorem euclidean_pair (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (h0 : (0 : E n) ∈ interior (C : Set (E n))) (hv : volume.real (C : Set (E n)) = 1)
    (hm : ∀ v : E n, volume.real ((K : Set (E n)) ∩ (v +ᵥ (L : Set (E n)))) ≤ 1) :
    ∃ P : Bodies n, Position P K L C ∧ volume.real (P.K ∩ P.L) = P.M ∧ P.M = 1 := by
  let e : E n ≃L[ℝ] Space n := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  have he (X : Set (E n)) : volume.real (e '' X) = volume.real X := by
    have hp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin n)
    have ha := hp.measure_preimage_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding (e '' X)
    rw [Set.preimage_image_eq _ e.injective] at ha
    exact congrArg ENNReal.toReal ha.symm
  have hne (X : Set (E n)) (hx : (0 : E n) ∈ interior X) :
      (interior (e '' X)).Nonempty := by
    change (interior (e.toHomeomorph '' X)).Nonempty
    rw [← e.toHomeomorph.image_interior]
    exact ⟨_,0,hx,rfl⟩
  have ht := h0
  rw [hi,interior_inter] at ht
  let P := Bodies.ofSets (e '' (K : Set (E n))) (e '' (L : Set (E n)))
    (K.isCompact.image e.continuous) (L.isCompact.image e.continuous)
    (K.convex.linear_image e.toLinearEquiv.toLinearMap)
    (L.convex.linear_image e.toLinearEquiv.toLinearMap) (hne _ ht.1) (hne _ ht.2)
  have hu : volume.real (P.K ∩ P.L) = 1 := by
    change volume.real ((e '' (K : Set (E n))) ∩ (e '' (L : Set (E n)))) = 1
    rw [← image_inter e.injective,← hi,he,hv]
  have hx : P.M = 1 := by
    apply P.maximum.unique
    refine ⟨⟨0, ?_⟩, ?_⟩
    · simpa only [shift,zero_add,image_id',Function.id_def] using hu
    rintro _ ⟨v,rfl⟩
    obtain ⟨w,rfl⟩ := e.surjective v
    have ha : e '' ((K : Set (E n)) ∩ (w +ᵥ (L : Set (E n)))) = P.K ∩ shift (e w) P.L := by
      rw [image_inter e.injective]
      change e '' (K : Set (E n)) ∩ e '' ((w + ·) '' (L : Set (E n))) =
        e '' (K : Set (E n)) ∩ ((e w + ·) '' (e '' (L : Set (E n))))
      rw [image_image,image_image]
      simp only [map_add]
    change volume.real (P.K ∩ shift (e w) P.L) ≤ 1
    rw [← ha,he]
    exact hm w
  refine ⟨P, ⟨⟨0,0,?_,?_⟩,(he _).symm,(he _).symm,?_,hi,h0,hv,hm⟩,hu.trans hx.symm,hx⟩
  · rw [zero_vadd]
    exact (e.symm_image_image _).symm
  · rw [zero_vadd]
    exact (e.symm_image_image _).symm
  · change _ = volume.real (e '' (K : Set (E n)) + e '' (L : Set (E n)))
    rw [← Set.image_add,he,ConvexBody.coe_add]

end Dar
