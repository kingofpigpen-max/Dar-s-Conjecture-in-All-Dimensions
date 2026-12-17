module

public import Dar.ShiftSquare
public import Dar.SphereVanishing

@[expose] public section

/-!
# A natural form of reduced Alexander duality on spheres

We choose a common pole outside both open sets. Restriction on the
complements, relative to that pole, corresponds to the inclusion on
reduced singular homology. The pole need not lie in the interior of
the complement.
-/

open CategoryTheory Limits TauCeti AlgebraicGeometry AlgebraicTopology Set Topology Metric Module

namespace Dar.Vanishing

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {X : Type} [TopologicalSpace X]

omit [FiniteDimensional ℝ F] in
theorem compactificationSquare (e : SphereComp F ≃ₜ X) {z : X} (he : e (sphereInfty F) = z)
    {A B : Set X} (i : A ⊆ B) (hz : z ∉ B) (p : ℕ) :
    SquareIso (complementMap z p i)
      (nbhdCohomologyRes (X := TopCat.of (SphereComp F))
        (closedCompactify_mono F (compl_subset_compl.mpr (chartSet_mono e i)))
        (Set.Subset.refl ({sphereInfty F} : Set (SphereComp F))) p) := by
  let f : C(SphereComp F,X) := e
  have hz' : e (sphereInfty F) ∉ B := he.symm ▸ hz
  have hA : f '' closedCompactify F (chartSet e A)ᶜ = Aᶜ := by
    rw [chart_complement e (fun hx => hz' (i hx))]
    exact e.image_preimage _
  have hB : f '' closedCompactify F (chartSet e B)ᶜ = Bᶜ := by
    rw [chart_complement e hz']
    exact e.image_preimage _
  have h₁ := pointedMap_open (f := f) e.isOpenEmbedding hA (y := sphereInfty F) he p
  have h₂ := pointedMap_open (f := f) e.isOpenEmbedding hB (y := sphereInfty F) he p
  refine ⟨@asIso _ _ _ _ _ h₁,@asIso _ _ _ _ _ h₂,?_⟩
  exact pointedMap_naturality f (hB ▸ mapsTo_image _ _) (hA ▸ mapsTo_image _ _) he
    (compl_subset_compl.mpr i)
    (closedCompactify_mono F (compl_subset_compl.mpr (chartSet_mono e i))) p

/-- Naturality of reduced Alexander duality, expressed as a square
independent of any chosen chart on the sphere. -/
theorem sphere_duality {A B : Set ↥(sphere (0 : E) 1)} {z : sphere (0 : E) 1}
    (i : A ⊆ B) (ho : IsOpen A) (ho' : IsOpen B) (hz : z ∉ B)
    {p k : ℕ} (hd : p + 2 + k = finrank ℝ E) :
    SquareIso (complementMap z p i) (inclusionMap ratMod k i) := by
  obtain ⟨d,hde,e,he⟩ := sphere_chart z
  let F := EuclideanSpace ℝ (Fin d)
  have hd' : finrank ℝ F = d := finrank_euclideanSpace_fin
  have hp : p < finrank ℝ F := by omega
  obtain rfl : k = finrank ℝ F - p - 1 := by omega
  have hz' : e (sphereInfty _) ∉ B := by rw [he]; exact hz
  let q := finrank ℝ F - p - 1
  have h₁ := compactificationSquare e he i hz p
  have h₂ : SquareIso
      (nbhdCohomologyRes (X := TopCat.of (SphereComp F))
        (closedCompactify_mono F (compl_subset_compl.mpr (chartSet_mono e i)))
        (Set.Subset.refl ({sphereInfty F} : Set (SphereComp F))) p)
      (inclusionMap ratMod q (chartSet_mono e i)) :=
    ⟨reducedAlexanderDualityIso (chartSet_open e ho) hp,
      reducedAlexanderDualityIso (chartSet_open e ho') hp,
      reducedAlexanderDualityIso_hom_naturality (chartSet_open e ho) (chartSet_open e ho')
        (chartSet_mono e i) hp⟩
  have h₃ : SquareIso (inclusionMap ratMod q (chartSet_mono e i)) (inclusionMap ratMod q i) :=
    ⟨chartIso e ratMod (fun hx => hz' (i hx)) q,chartIso e ratMod hz' q,
      chartIso_naturality e ratMod hz' i q⟩
  exact (h₁.trans h₂).trans h₃

end Dar.Vanishing
