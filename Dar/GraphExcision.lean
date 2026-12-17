module

public import Dar.GraphProduct
public import Dar.GraphGeometry
public import TauCeti.AlgebraicTopology.Singular.Excision
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

@[expose] public section

/-!
# Excision for admissible graphs

Over the exterior of the closed set, the overlap projects with
acyclic fibers and the full exterior projects by a homotopy
equivalence. Hence the relative homology of the exterior modulo
the overlap vanishes. Excision identifies it with the homology
of the entire graph space modulo its product part.
-/

open Set Metric CategoryTheory Limits AlgebraicTopology TauCeti

namespace Dar.Vanishing.Graph

noncomputable section

variable {X : Type} [TopologicalSpace X]

/-- Excision for an open cover when the overlap carries all the
homology of the first open set. -/
theorem cover_epi (A B : Set X) (ha : IsOpen A) (hb : IsOpen B) (hcov : A ∪ B = univ)
    (hi : ∀ n, IsIso ((homology n).map (TopCat.ofHom
      (ContinuousMap.subtypeVal (Subtype.val ⁻¹' B : Set ↥A)))))
    (n : ℕ) : Epi ((homology n).map (TopCat.ofHom (ContinuousMap.subtypeVal B))) := by
  let P := TopPair.interPair (X := TopCat.of X) A B
  have hi' (k : ℕ) : IsIso (SSet.homologyMap (TopCat.toSSet.map P.map) coeff k) := hi k
  have hz : IsZero (P.singularHomology coeff n) := by
    cases n with
    | zero => exact P.isZero_singularHomology_zero_of_epi coeff inferInstance
    | succ k =>
      exact P.isZero_singularHomology_of_epi_of_mono coeff (m := k) rfl inferInstance inferInstance
  have he : interior A ∪ interior B = univ := by rwa [ha.interior_eq,hb.interior_eq]
  have h := TopPair.isIso_singularHomologyMap_excisionMap (X := TopCat.of X) coeff A B he n
  exact (TopPair.ofSubset (X := TopCat.of X) B).epi_homologyMap_map_of_isZero coeff
    (hz.of_iso (@asIso _ _ _ _ _ h).symm)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {U : Set ↥(sphere (0 : V) 1)}

/-- On the exterior, inclusion of the overlap induces isomorphisms
in all degrees. -/
theorem overlap_iso (hne : U.Nonempty) (ha : ∀ k, Subsingleton (singularGroup k ↥U))
    (n : ℕ) :
    IsIso ((homology n).map (TopCat.ofHom (ContinuousMap.subtypeVal (overlap U)))) := by
  let f := TopCat.ofHom (ContinuousMap.subtypeVal (overlap U))
  let p := TopCat.ofHom (first U)
  let e : TopCat.of ↥(overlap U) ≅ TopCat.of (↥(closure U)ᶜ × ↥U) :=
    TopCat.isoOfHomeo (overlapEquiv U)
  let q := TopCat.ofHom (ContinuousMap.fst : C(↥(closure U)ᶜ × ↥U,↥(closure U)ᶜ))
  have he : f ≫ p = e.hom ≫ q := rfl
  have hp : IsIso ((homology n).map p) := (exteriorEquiv U).isIso_homologyMap coeff n
  have hq : IsIso ((homology n).map q) := projection_iso _ hne.coe_sort.some ha n
  have hcomp : IsIso ((homology n).map f ≫ (homology n).map p) := by
    rw [← CategoryTheory.Functor.map_comp,he,CategoryTheory.Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right ((homology n).map f) ((homology n).map p)

/-- The second projection is zero in every positive degree. On the
product part this follows from acyclicity of U, and the product part
surjects onto the homology of the entire graph space. -/
theorem second_zero (ho : IsOpen U) (hne : U.Nonempty)
    (ha : ∀ k, Subsingleton (singularGroup k ↥U)) (n : ℕ) :
    (homology (n+1)).map (TopCat.ofHom (second U)) = 0 := by
  let i := TopCat.ofHom (ContinuousMap.subtypeVal (inside U))
  have hi : Epi ((homology (n+1)).map i) := cover_epi (exterior U) (inside U)
    (open_exterior U) (open_inside U ho) (cover U) (overlap_iso hne ha) _
  let g : C(↥(inside U),↥U) := ⟨fun x => ⟨x.val.val.2,x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).snd.subtype_mk _⟩
  have he : i ≫ TopCat.ofHom (second U) =
      TopCat.ofHom g ≫ TopCat.ofHom (ContinuousMap.subtypeVal U) := rfl
  rw [← cancel_epi ((homology (n+1)).map i),comp_zero,← CategoryTheory.Functor.map_comp,
    he,CategoryTheory.Functor.map_comp,(ordinary_zero ha n).eq_of_src
      ((homology (n+1)).map (TopCat.ofHom (ContinuousMap.subtypeVal U))) 0,comp_zero]

/-- A self-map carrying the closure of a nonempty open acyclic set
into that set, and having no fixed point outside it, acts by zero on
all positive-dimensional real homology groups of the sphere. -/
theorem map_zero (ho : IsOpen U) (hne : U.Nonempty)
    (ha : ∀ k, Subsingleton (singularGroup k ↥U))
    (f : C(↥(sphere (0 : V) 1),↥(sphere (0 : V) 1)))
    (hi : MapsTo f (closure U) U) (hf : ∀ x, x ∉ U → f x ≠ x) (n : ℕ) :
    (homology (n+1)).map (TopCat.ofHom f) = 0 := by
  have hg (x) : (x,f x) ∈ pairs U := by
    by_cases hx : x ∈ closure U
    · exact Or.inl (hi hx)
    · exact Or.inr ⟨hx,hf x (fun h => hx (subset_closure h))⟩
  let g : C(↥(sphere (0 : V) 1),↥(pairs U)) :=
    ⟨fun x => ⟨(x,f x),hg x⟩,(continuous_id.prodMk f.continuous).subtype_mk _⟩
  have he : TopCat.ofHom f = TopCat.ofHom g ≫ TopCat.ofHom (second U) := rfl
  rw [he,CategoryTheory.Functor.map_comp,second_zero ho hne ha n,comp_zero]

end

end Dar.Vanishing.Graph
