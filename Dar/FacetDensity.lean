module

public import Dar.Competitor
public import PaperLib.Geometry.Convex.MixedVolume.MinkowskiPolytope
public import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchelBase
public import PaperLib.Geometry.Convex.Zonotope
public import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

@[expose] public section

/-!
# Surface area densities of polytopes

In one fixed direction, mixed surface area is the mixed volume of the
exposed faces in the same orthogonal hyperplane. The faces can have zero
volume. Brunn–Minkowski applies because they are nonempty and compact.
-/

open MeasureTheory Set Metric Convex Module
open scoped Pointwise

namespace Dar.FacetDensity

open Competitor

variable {j : ℕ} {K L : ConvexBody (E (j+1))}

/-- The mixed area of a singleton, with the mixed volume in real units. -/
theorem mixed_singleton (M : Fin j → ConvexBody (E (j+1)))
    (hM : ∀ i, IsPolytope (M i : Set (E (j+1)))) (u : U (j+1)) :
    (mixedSurfaceAreaMeasure M).real {u} =
      ConvexBody.mixedVolume (fun i => facetBody (mem_sphere_zero_iff_norm.mp u.2) (M i)) := by
  rw [Measure.real, mixedSurfaceAreaMeasure_polytope_singleton M hM u,
    ConvexBody.mixedVolume_eq_convex_mixedVolume]
  exact ENNReal.toReal_ofReal (Convex.mixedVolume_nonneg
    (fun i => facetBody (mem_sphere_zero_iff_norm.mp u.2) (M i)))

/-- A surface area atom is the volume of the corresponding exposed face. -/
theorem singleton (hK : IsPolytope (K : Set (E (j+1)))) (u : U (j+1)) :
    (ConvexBody.areaMeasure j K).real {u} =
      volume.real (facetBody (mem_sphere_zero_iff_norm.mp u.2) K : Set (E j)) := by
  rw [ConvexBody.areaMeasure_eq_mixedSurfaceAreaMeasure, mixed_singleton _ (fun _ => hK) u,
    ConvexBody.mixedVolume_eq_convex_mixedVolume, Convex.mixedVolume_const]

/-- Brunn–Minkowski for the two faces with normal `u`. No assumption on
the location of the origin or the dimensions of the faces is needed. -/
theorem polytope (hj : 1 ≤ j) (hK : IsPolytope (K : Set (E (j+1))))
    (hL : IsPolytope (L : Set (E (j+1)))) (u : U (j+1)) :
    (ConvexBody.areaMeasure j K).real {u} ^ (j : ℝ)⁻¹ +
      (ConvexBody.areaMeasure j L).real {u} ^ (j : ℝ)⁻¹ ≤
      (ConvexBody.areaMeasure j (K + L)).real {u} ^ (j : ℝ)⁻¹ := by
  have hsum : IsPolytope (↑(K + L) : Set (E (j+1))) := by
    rw [ConvexBody.coe_add]
    exact hK.add hL
  rw [singleton hK, singleton hL, singleton hsum, facetBody_add, ConvexBody.coe_add]
  let A := facetBody (mem_sphere_zero_iff_norm.mp u.2) K
  let B := facetBody (mem_sphere_zero_iff_norm.mp u.2) L
  have hdim : finrank ℝ (E j) ≠ 0 := by rw [finrank_euclideanSpace_fin]; omega
  have h := TauCeti.volume_real_rpow_add_volume_real_rpow_le hdim A.nonempty B.nonempty
    B.isCompact.measurableSet.nullMeasurableSet (A.isCompact.add B.isCompact).measure_lt_top.ne
  rw [finrank_euclideanSpace_fin] at h
  exact h

/-- The same inequality in the normalization of the first variation. -/
theorem area_polytope (hj : 1 ≤ j) (hK : IsPolytope (K : Set (E (j+1))))
    (hL : IsPolytope (L : Set (E (j+1))))
    (h0K : 0 ∈ interior (K : Set (E (j+1)))) (h0L : 0 ∈ interior (L : Set (E (j+1))))
    (u : U (j+1)) :
    (area K).real {u} ^ (j : ℝ)⁻¹ + (area L).real {u} ^ (j : ℝ)⁻¹ ≤
      (area (K + L)).real {u} ^ (j : ℝ)⁻¹ := by
  have h0 : 0 ∈ interior (↑(K + L) : Set (E (j+1))) := by
    rw [ConvexBody.coe_add]
    exact interior_mono (show (K : Set (E (j+1))) ⊆ (K : Set _) + (L : Set _) from
      fun x hx => ⟨x, hx, 0, interior_subset h0L, add_zero x⟩) h0K
  have hn : 1 ≤ j + 1 := by omega
  unfold area
  rw [lpSurfaceAreaMeasure_one_eq_areaMeasure hn K h0K,
    lpSurfaceAreaMeasure_one_eq_areaMeasure hn L h0L,
    lpSurfaceAreaMeasure_one_eq_areaMeasure hn _ h0]
  exact polytope hj hK hL u

/-- Aleksandrov–Fenchel for mixed surface area atoms with arbitrary
polytopes in the remaining slots. -/
theorem mixed_af (hj : 2 ≤ j) (hK : IsPolytope (K : Set (E (j+1))))
    (hL : IsPolytope (L : Set (E (j+1)))) (M : Fin j → ConvexBody (E (j+1)))
    (hM : ∀ i, IsPolytope (M i : Set (E (j+1)))) (u : U (j+1)) :
    let S := fun X Y => (mixedSurfaceAreaMeasure
      (Function.update (Function.update M ⟨0, by omega⟩ X) ⟨1, by omega⟩ Y)).real {u}
    S K K * S L L ≤ S K L ^ 2 := by
  let a : Fin j := ⟨0, by omega⟩
  let b : Fin j := ⟨1, by omega⟩
  let F := facetBody (mem_sphere_zero_iff_norm.mp u.2)
  have aux (X Y : ConvexBody (E (j+1))) (hx : IsPolytope (X : Set (E (j+1))))
      (hy : IsPolytope (Y : Set (E (j+1)))) :
      (mixedSurfaceAreaMeasure (Function.update (Function.update M a X) b Y)).real {u} =
        ConvexBody.mixedVolume (Function.update (Function.update (F ∘ M) a (F X)) b (F Y)) := by
    rw [mixed_singleton]
    · congr 1
      funext i
      simp only [Function.update_apply, Function.comp_apply, F]
      split_ifs <;> rfl
    · intro i
      simp only [Function.update_apply]
      split_ifs <;> first | exact hx | exact hy | exact hM i
  dsimp only
  rw [aux K K hK hK, aux L L hL hL, aux K L hK hL]
  exact ConvexBody.mixedVolume_update_sq_ge_mul hj (F K) (F L) (F ∘ M)

end Dar.FacetDensity
