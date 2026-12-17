module

public import Dar.PrismEnvelope

@[expose] public section

/-!
# Cylindrical reduction of the maximum overlap

If the first contact normals are orthogonal to the kernel of a linear
map, their supporting halfspaces contain the entire inverse image of the
projected first body. The comparison for the retained halfspaces then
applies to every translate of the second body.
-/

open MeasureTheory Set
open scoped Pointwise RealInnerProductSpace

namespace Dar.Competitor

variable {n r : ℕ} {P : Bodies n} {K L C : ConvexBody (E n)}
  {μ ν : Measure (U n)}

/-- Each supporting functional in the first family is constant on fibers. -/
theorem cylinder_subset_envelope (K : ConvexBody (E n)) (T : E n →L[ℝ] E r)
    (hs : ∀ u ∈ μ.support, u.val ∈ (LinearMap.ker T.toLinearMap)ᗮ) :
    T ⁻¹' (T '' (K : Set (E n))) ⊆ Prism.envelope K μ := by
  rintro x ⟨y,hy,he⟩ u hu
  have hk : x - y ∈ LinearMap.ker T.toLinearMap := by
    change T (x-y) = 0
    rw [map_sub,he,sub_self]
  have he' := (Submodule.mem_orthogonal _ _).mp (hs u hu) _ hk
  rw [inner_sub_left,sub_eq_zero] at he'
  exact he'.le.trans (K.inner_le_innerSupportFun _ hy)

/-- The cylinder gives the original intersection at zero and no larger
intersection at any other translation. -/
theorem Position.cylinder (pos : Position P K L C) (hn : 2 ≤ n)
    (hc : Contacts K L C μ ν) (T : E n →L[ℝ] E r)
    (hs : ∀ u ∈ μ.support, u.val ∈ (LinearMap.ker T.toLinearMap)ᗮ) :
    (C : Set (E n)) = (L : Set (E n)) ∩ T ⁻¹' (T '' (K : Set (E n))) ∧
      ∀ z : E n, volume.real ((z +ᵥ (L : Set (E n))) ∩ T ⁻¹' (T '' (K : Set (E n)))) ≤ 1 := by
  have hn' : 0 < n := by omega
  have hsub := cylinder_subset_envelope K T hs
  constructor
  · apply Subset.antisymm
    · rw [pos.inter,inter_comm]
      exact inter_subset_inter_right _ (subset_preimage_image _ _)
    rw [← Prism.envelope_inter hn' hc pos.inter,inter_comm]
    exact inter_subset_inter hsub Subset.rfl
  · intro z
    rw [inter_comm]
    refine (measureReal_mono (inter_subset_inter hsub Subset.rfl) ?_).trans
      (Prism.envelope_overlap_le hn' hc z)
    exact ((L.isCompact.vadd z).inter_left (Prism.closed_envelope K μ)).measure_lt_top.ne

/-- Projection commutes with the intersection for the selected map. -/
theorem Position.cylinder_image (pos : Position P K L C) (hn : 2 ≤ n)
    (hc : Contacts K L C μ ν) (T : E n →L[ℝ] E r)
    (hs : ∀ u ∈ μ.support, u.val ∈ (LinearMap.ker T.toLinearMap)ᗮ) :
    T '' (C : Set (E n)) = T '' (K : Set (E n)) ∩ T '' (L : Set (E n)) := by
  rw [(pos.cylinder hn hc T hs).1, image_inter_preimage, inter_comm]

end Dar.Competitor
