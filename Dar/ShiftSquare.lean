module

public import Dar.NeighborhoodRetract

@[expose] public section

/-!
# Comparing maps at two levels

Duality, a retraction of the complements and extension of scalars
must preserve the same inclusion map. We record this compatibility
as a commutative square with invertible vertical arrows.
-/

open CategoryTheory Limits TauCeti AlgebraicGeometry AlgebraicTopology Set Topology

namespace Dar.Vanishing

noncomputable section

variable {R : Type} [Ring R]
variable {A B C D E F : ModuleCat.{0} R}

/-- Two module maps identified by isomorphisms of their sources and targets. -/
def SquareIso (f : A ⟶ B) (g : C ⟶ D) : Prop :=
  ∃ u : A ≅ C, ∃ v : B ≅ D, u.hom ≫ g = f ≫ v.hom

namespace SquareIso

variable {f : A ⟶ B} {g : C ⟶ D} {h : E ⟶ F}

theorem symm (s : SquareIso f g) : SquareIso g f := by
  obtain ⟨u,v,huv⟩ := s
  refine ⟨u.symm,v.symm,?_⟩
  apply (cancel_epi u.hom).mp
  change u.hom ≫ u.inv ≫ f = u.hom ≫ g ≫ v.inv
  rw [Iso.hom_inv_id_assoc,← Category.assoc u.hom g,huv,Category.assoc,Iso.hom_inv_id,
    Category.comp_id]

theorem trans (s : SquareIso f g) (t : SquareIso g h) : SquareIso f h := by
  obtain ⟨u,v,h₁⟩ := s
  obtain ⟨a,b,h₂⟩ := t
  refine ⟨u ≪≫ a,v ≪≫ b,?_⟩
  change (u.hom ≫ a.hom) ≫ h = f ≫ v.hom ≫ b.hom
  rw [Category.assoc,h₂,← Category.assoc,h₁,Category.assoc]

theorem map {S : Type} [Ring S] (s : SquareIso f g)
    (P : ModuleCat.{0} R ⥤ ModuleCat.{0} S) : SquareIso (P.map f) (P.map g) := by
  obtain ⟨u,v,huv⟩ := s
  refine ⟨P.mapIso u,P.mapIso v,?_⟩
  change P.map u.hom ≫ P.map g = P.map f ≫ P.map v.hom
  rw [← P.map_comp,← P.map_comp,huv]

theorem linearEquiv (s : SquareIso f g) :
    ∃ u : A ≃ₗ[R] C, ∃ v : B ≃ₗ[R] D, ∀ x, v (f.hom x) = g.hom (u x) := by
  obtain ⟨u,v,huv⟩ := s
  exact ⟨u.toLinearEquiv,v.toLinearEquiv,fun x =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom huv.symm) x⟩

end SquareIso

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The map induced by inclusion of subsets with arbitrary coefficients. -/
abbrev inclusionMap (M : ModuleCat.{0} R) (k : ℕ) {U V : Set X} (i : U ⊆ V) :=
  (reducedSingularHomologyFunctor M k).map (TopCat.ofHom (ContinuousMap.inclusion i))

/-- Restriction in the neighborhood cohomology of the complements. -/
abbrev complementMap (x : X) (p : ℕ) {U V : Set X} (i : U ⊆ V) :
    pointed Uᶜ x p ⟶ pointed Vᶜ x p :=
  nbhdCohomologyRes (X := TopCat.of X) (compl_subset_compl.mpr i) Subset.rfl p

theorem changeCoefficients {U V : Set X} (i : U ⊆ V) (k : ℕ) :
    SquareIso ((ModuleCat.extendScalars (algebraMap ℚ ℝ)).map (inclusionMap ratMod k i))
      (inclusionMap (ModuleCat.of ℝ ℝ) k i) := by
  let e := reducedSingularHomologyRatToRealIso k
  exact ⟨e.app (TopCat.of ↥U),e.app (TopCat.of ↥V),
    (e.hom.naturality (TopCat.ofHom (ContinuousMap.inclusion i))).symm⟩

theorem SquareIso.toReal {U V : Set X} {U' V' : Set Y} {i : U ⊆ V} {j : U' ⊆ V'}
    {k l : ℕ} (h : SquareIso (inclusionMap ratMod k i) (inclusionMap ratMod l j)) :
    SquareIso (inclusionMap (ModuleCat.of ℝ ℝ) k i) (inclusionMap (ModuleCat.of ℝ ℝ) l j) :=
  ((changeCoefficients i k).symm.trans (h.map (ModuleCat.extendScalars (algebraMap ℚ ℝ)))).trans
    (changeCoefficients j l)

/-- Homeomorphisms of two pairs which commute with their inclusions
give equivalent inclusion maps in every degree. -/
theorem inclusionSquare {U V : Set X} {U' V' : Set Y} (i : U ⊆ V) (i' : U' ⊆ V')
    (e : ↥U ≃ₜ U') (f : ↥V ≃ₜ V')
    (h : ∀ x : U, (e x).val = (f (Set.inclusion i x)).val)
    (M : ModuleCat.{0} R) (k : ℕ) : SquareIso (inclusionMap M k i) (inclusionMap M k i') := by
  let H := reducedSingularHomologyFunctor M k
  let a : TopCat.of ↥U ≅ TopCat.of ↥U' := TopCat.isoOfHomeo e
  let b : TopCat.of ↥V ≅ TopCat.of ↥V' := TopCat.isoOfHomeo f
  have hcomm : a.hom ≫ TopCat.ofHom (ContinuousMap.inclusion i') =
      TopCat.ofHom (ContinuousMap.inclusion i) ≫ b.hom :=
    TopCat.ext fun x => Subtype.ext (h x)
  refine ⟨H.mapIso a,H.mapIso b,?_⟩
  exact (H.map_comp _ _).symm.trans ((congrArg H.map hcomm).trans (H.map_comp _ _))

/-- Natural comparison of the complements at two levels. The two
neighborhoods and the two deformations may be chosen independently. -/
theorem complementSquare [CompactSpace X] {U V : Set X} (j : C(Y,X))
    (i : U ⊆ V) (ho : IsOpen U) (ho' : IsOpen V)
    (hu : NearRetract j Uᶜ) (hv : NearRetract j Vᶜ) (y : Y) (p : ℕ) :
    SquareIso (complementMap (j y) p i)
      (complementMap y p (show j ⁻¹' U ⊆ j ⁻¹' V from preimage_mono i)) := by
  have h₁ := hu.isIso ho.isClosed_compl.isCompact y p
  have h₂ := hv.isIso ho'.isClosed_compl.isCompact y p
  refine ⟨@asIso _ _ _ _ _ h₁,@asIso _ _ _ _ _ h₂,?_⟩
  exact pointedMap_naturality j (mapsTo_preimage j Vᶜ) (mapsTo_preimage j Uᶜ) rfl
    (compl_subset_compl.mpr i) (preimage_mono (compl_subset_compl.mpr i)) p

end

end Dar.Vanishing
