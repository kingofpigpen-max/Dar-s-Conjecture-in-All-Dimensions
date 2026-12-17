module

public import Dar.Schwarz
public import Dar.Rearrangement

@[expose] public section

/-!
# Symmetrizing an intersection in a cylinder

On each fiber the intersection is either empty or the entire fiber
of the second body. The same assertion holds for the rearrangement,
even for a nonempty fiber of volume zero.
-/

open Set MeasureTheory
open scoped Pointwise

namespace Dar.Schwarz
open Competitor Selection

variable {n r : ℕ} {K L C : ConvexBody (E n)} {W : Submodule ℝ (E n)}
variable {T : E n →L[ℝ] E r}

theorem equisectional_symBody (hdim : 0 < Module.finrank ℝ W) (X : ConvexBody (E n)) :
    Equisectional W (symBody hdim X) X :=
  fiber_measure_symBody hdim X

theorem volume_symBody (hdim : 0 < Module.finrank ℝ W) (X : ConvexBody (E n)) :
    volume.real (symBody hdim X : Set (E n)) = volume.real (X : Set (E n)) :=
  (equisectional_symBody hdim X).volume_eq

private theorem fiber_inside (hC : (C : Set (E n)) = (L : Set (E n)) ∩ T ⁻¹' (T '' (K : Set (E n))))
    (x : (LinearMap.ker T.toLinearMap)ᗮ) (hx : T x.val ∈ T '' (K : Set (E n))) :
    fiber (LinearMap.ker T.toLinearMap) C x = fiber (LinearMap.ker T.toLinearMap) L x := by
  ext y
  simp [fiber,hC,map_add,hx]

theorem sym_cylinder (hdim : 0 < Module.finrank ℝ (LinearMap.ker T.toLinearMap))
    (hC : (C : Set (E n)) = (L : Set (E n)) ∩ T ⁻¹' (T '' (K : Set (E n)))) :
    (symBody hdim C : Set (E n)) =
      (symBody hdim L : Set (E n)) ∩ T ⁻¹' (T '' (K : Set (E n))) := by
  let W := LinearMap.ker T.toLinearMap
  suffices h : ∀ (x : Wᗮ) (y : W),
      ((x : E n) + (y : E n) ∈ symBody hdim C ↔
        (x : E n) + (y : E n) ∈ symBody hdim L ∧ T ((x : E n) + (y : E n)) ∈ T '' (K : Set (E n))) by
    ext z
    change z ∈ symBody hdim C ↔ z ∈ symBody hdim L ∧ T z ∈ T '' (K : Set (E n))
    simpa only [decompose] using h (Wᗮ.orthogonalProjectionOnto z) (W.orthogonalProjectionOnto z)
  intro x y
  have hy : T y.val = 0 := y.property
  rw [mem_symBody,mem_symBody,map_add,hy,add_zero]
  by_cases hx : T x.val ∈ T '' (K : Set (E n))
  · unfold fiberRadius
    rw [fiber_inside hC x hx,and_iff_left hx]
  · rw [iff_false_intro hx,and_false,iff_false]
    rintro ⟨⟨v,hv⟩,_⟩
    change x.val + v.val ∈ (C : Set (E n)) at hv
    rw [hC] at hv
    have he : T (x.val + v.val) ∈ T '' (K : Set (E n)) := hv.2
    rw [map_add,show T v.val = 0 from v.property,add_zero] at he
    exact hx he

theorem sym_inter (hdim : 0 < Module.finrank ℝ (LinearMap.ker T.toLinearMap))
    (hC : (C : Set (E n)) = (L : Set (E n)) ∩ T ⁻¹' (T '' (K : Set (E n))))
    (hi : symBody hdim C ≤ symBody hdim K)
    (he : T '' (symBody hdim K : Set (E n)) = T '' (K : Set (E n))) :
    (symBody hdim C : Set (E n)) = (symBody hdim K : Set (E n)) ∩ symBody hdim L := by
  have h := sym_cylinder hdim hC
  refine Subset.antisymm (subset_inter hi (h.subset.trans inter_subset_left)) ?_
  rw [h,← he,inter_comm]
  exact inter_subset_inter_right _ (subset_preimage_image _ _)

end Dar.Schwarz
