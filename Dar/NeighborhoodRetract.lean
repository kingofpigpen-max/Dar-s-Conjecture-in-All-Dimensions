module

public import Dar.NearRetract
public import Dar.AlexanderChart

@[expose] public section

/-!
# Natural retractions in neighborhood cohomology

The projection need not extend to the entire sphere. Restriction to
an open neighborhood is an isomorphism, so we may compare the projection
with the identity on this smaller domain.
-/

open CategoryTheory Limits AlgebraicGeometry Set Topology

namespace Dar.Vanishing

noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The cohomology of K relative to one point in the ambient space X. -/
abbrev pointed (K : Set X) (x : X) (p : ℕ) : ModuleCat.{0} ℚ :=
  nbhdCohomology (TopCat.of X) K {x} p

/-- Pullback by a map preserving the chosen points. -/
def pointedMap (f : C(Y,X)) {K : Set X} {L : Set Y} {x : X} {y : Y}
    (hK : MapsTo f L K) (hx : f y = x) (p : ℕ) : pointed K x p ⟶ pointed L y p :=
  nbhdCohomologyMap (TopCat.ofHom f) hK (mapsTo_singleton.mpr hx) p

theorem pointedMap_comp {Z : Type} [TopologicalSpace Z] (f : C(Y,X)) (g : C(Z,Y))
    {K : Set X} {L : Set Y} {M : Set Z} {x : X} {y : Y} {z : Z}
    (hK : MapsTo f L K) (hL : MapsTo g M L) (hx : f y = x) (hy : g z = y) (p : ℕ) :
    pointedMap f hK hx p ≫ pointedMap g hL hy p =
      pointedMap (f.comp g) (hK.comp hL) ((congrArg f hy).trans hx) p :=
  nbhdCohomologyMap_comp (TopCat.ofHom g) (TopCat.ofHom f) _ _ _ _ _

theorem pointedMap_open {f : C(Y,X)} (hf : IsOpenEmbedding f)
    {K : Set X} {L : Set Y} {x : X} {y : Y} (hK : f '' L = K) (hx : f y = x) (p : ℕ) :
    IsIso (pointedMap f (hK ▸ mapsTo_image f L) hx p) := by
  have aux (A B : Set X) (hA : f '' L = A) (hB : f '' ({y} : Set Y) = B) :
      IsIso (nbhdCohomologyMap (TopCat.ofHom f) (hA ▸ mapsTo_image f L)
        (hB ▸ mapsTo_image f {y}) p) := by
    subst A B
    exact isIso_nbhdCohomologyMap_of_isOpenEmbedding (TopCat.ofHom f) hf p
  exact aux K {x} hK (by rw [image_singleton,hx])

theorem pointedMap_naturality (f : C(Y,X)) {K K' : Set X} {L L' : Set Y} {x : X} {y : Y}
    (hK : MapsTo f L K) (hK' : MapsTo f L' K') (hx : f y = x)
    (i : K ⊆ K') (j : L ⊆ L') (p : ℕ) :
    pointedMap f hK' hx p ≫ nbhdCohomologyRes (X := TopCat.of Y) j Subset.rfl p =
      nbhdCohomologyRes (X := TopCat.of X) i Subset.rfl p ≫ pointedMap f hK hx p := by
  unfold pointedMap
  rw [nbhdCohomologyMap_comp_res,nbhdCohomologyRes_comp_map]

private theorem iso_of_retraction_triangle {A B C : ModuleCat.{0} ℚ}
    (f : A ⟶ B) (g : B ⟶ C) (b : C ⟶ B) (u : A ⟶ C) (hu : IsIso u)
    (hfg : f ≫ g = u) (hgb : g ≫ b = 𝟙 _) (hub : u ≫ b = f) : IsIso f := by
  obtain ⟨u',hu₁,hu₂⟩ := hu.out
  refine ⟨⟨g ≫ u',?_,?_⟩⟩
  · rw [← Category.assoc,hfg,hu₁]
  · rw [← hub,Category.assoc,← Category.assoc u',hu₂,Category.id_comp,hgb]

/-- A deformation near a compact set induces an isomorphism on its
neighborhood cohomology relative to any fixed point of the retraction. -/
theorem NearRetract.isIso {j : C(Y,X)} {K : Set X} (h : NearRetract j K)
    (hc : IsCompact K) (y : Y) (p : ℕ) :
    IsIso (pointedMap j (mapsTo_preimage j K) (rfl : j y = j y) p) := by
  obtain ⟨G,ho,hsub,hh,r,hr,H,hK,hfix⟩ := h
  let v := ContinuousMap.subtypeVal G
  let a : C(Y,↥G) := ⟨fun u => ⟨j u,hh u⟩,j.continuous.subtype_mk _⟩
  let M := v ⁻¹' K
  let L := j ⁻¹' K
  have hM : v '' M = K := image_preimage_eq_of_subset (by
    change K ⊆ range (Subtype.val : G → X)
    rwa [Subtype.range_coe])
  have hv : MapsTo v M K := mapsTo_preimage _ _
  have hj : MapsTo j L K := mapsTo_preimage _ _
  have ha : MapsTo a L M := fun _ hx => hx
  have hrM : MapsTo r M L := by
    intro u hu
    have h0 := hK 0 u hu
    rw [H.apply_zero] at h0
    exact h0
  let u := pointedMap v hv (rfl : v (a y) = j y) p
  let f := pointedMap j hj (rfl : j y = j y) p
  let g := pointedMap r hrM (hr y) p
  let b := pointedMap a ha (rfl : a y = a y) p
  have hu : IsIso u := pointedMap_open ho.isOpenEmbedding_subtypeVal hM
    (rfl : v (a y) = j y) p
  have hfg : f ≫ g = u := by
    have hmc : IsCompact M := IsEmbedding.subtypeVal.isCompact_iff.mpr (hM.symm ▸ hc)
    unfold f g u pointedMap
    rw [nbhdCohomologyMap_comp]
    exact nbhdCohomologyMap_eq_of_homotopy (X := TopCat.of ↥G) (Y := TopCat.of X)
      (f := TopCat.ofHom r ≫ TopCat.ofHom j) (g := TopCat.ofHom v)
      (A' := K) (B' := {j y}) hmc (isCompact_singleton (x := a y)) H hK
      (fun t => mapsTo_singleton.mpr (hfix t y)) p
  have hgb : g ≫ b = 𝟙 _ := by
    unfold g b pointedMap
    rw [nbhdCohomologyMap_comp,
      nbhdCohomologyMap_congr (show TopCat.ofHom a ≫ TopCat.ofHom r = 𝟙 (TopCat.of Y)
        from TopCat.ext hr) _ _ (fun _ hx => hx) (fun _ hx => hx),nbhdCohomologyMap_id]
  have hub : u ≫ b = f := by
    unfold u b f
    rw [pointedMap_comp]
    rfl
  exact iso_of_retraction_triangle f g b u hu hfg hgb hub

end

end Dar.Vanishing
