module

public import Dar.AlexanderChart

@[expose] public section

/-!
# Upper degrees of real reduced homology on the sphere

For an open subset omitting a pole we work in a Euclidean chart. In
the top degree, compactly supported cohomology in degree zero vanishes
because the compactifying sphere is connected. One degree lower,
reduced Alexander duality gives the same conclusion if the complement
of the open set is connected. The latter argument uses neighborhood
cohomology, so the complement need not be locally connected.
-/

open CategoryTheory Limits TauCeti AlgebraicGeometry AlgebraicTopology Set Topology Metric Module

namespace Dar.Vanishing

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {A : Set ↥(sphere (0 : E) 1)} {k : ℕ}

/-- Vanishing in and above the top degree of an open subset of a
finite-dimensional real normed space. -/
theorem rational_open_upper {U : Set F} (ho : IsOpen U) (hk : finrank ℝ F ≤ k) :
    IsZero ((reducedSingularHomologyFunctor ratMod k).obj (TopCat.of ↥U)) := by
  by_cases hk0 : k = 0
  · subst k
    let : Subsingleton F := (finrank_eq_zero_iff_of_free ℝ F).mp (by omega)
    cases isEmpty_or_nonempty ↥U with
    | inl h => exact isZero_reducedSingularHomologyFunctor_of_isEmpty ratMod (TopCat.of ↥U) 0
    | inr h =>
      let : PathConnectedSpace ↥U := by infer_instance
      exact isZero_reducedSingularHomologyFunctor_zero ratMod (TopCat.of ↥U)
  have hU := isOpenEmbedding_subtypeVal_topCat ho
  have hzero : IsZero (((singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj ratMod).obj
      (TopCat.of ↥U)) := by
    rcases hk.eq_or_lt with h | h
    · let e := sphereParametrization (E := EuclideanSpace ℝ (Fin (k+1))) (F := F)
        (sphereCompHomeoTopCatSphere F) (by simp [h])
      let : LocallyPathConnectedSpace (SphereComp F) :=
        locallyPathConnected_of_sphereParametrization e (d := k) (by simp)
      have hc := connected_of_sphereParametrization e
        (by rw [finrank_euclideanSpace_fin]; omega)
      have hzero := nbhd_zero_of_connected (X := TopCat.of (SphereComp F)) hc
        (show (closedCompactify F Uᶜ).Nonempty from ⟨_,sphereInfty_mem_closedCompactify _ _⟩)
        (subset_univ _)
      have hdeg : 0 + k = finrank ℝ F := (zero_add k).trans h.symm
      have := isIso_openDualityMap hU 0 k hdeg
      exact (hzero.of_iso (compactSupportNbhdIso ho 0)).of_iso
        (asIso (openDualityMap hU 0 k hdeg)).symm
    · exact isZero_singularHomology_of_gt hU h
  exact IsZero.of_mono_eq_zero ((reducedSingularHomologyι ratMod k).app (TopCat.of ↥U))
    (hzero.eq_of_tgt _ _)

/-- One degree lower the compactified complement must be connected. -/
theorem rational_open_penultimate {U : Set F} (ho : IsOpen U)
    (hc : _root_.IsConnected (closedCompactify F Uᶜ)) (hk : 1 + k = finrank ℝ F) :
    IsZero ((reducedSingularHomologyFunctor ratMod k).obj (TopCat.of ↥U)) := by
  let e := sphereParametrization (E := EuclideanSpace ℝ (Fin (finrank ℝ F + 1))) (F := F)
    (sphereCompHomeoTopCatSphere F) (by simp)
  let : LocallyPathConnectedSpace (SphereComp F) :=
    locallyPathConnected_of_sphereParametrization e (d := finrank ℝ F) (by simp)
  have hzero := nbhd_zero_of_connected (X := TopCat.of (SphereComp F)) hc
    (singleton_nonempty (sphereInfty F))
    (singleton_subset_iff.mpr (sphereInfty_mem_closedCompactify _ _))
  exact hzero.of_iso (reducedAlexanderDualityIsoOfAdd ho (p := 0) (q := k) hk).symm

/-- Every proper open subset of a sphere has zero reduced homology in
the dimension of that sphere and above. -/
theorem singular_sphere_upper (ho : IsOpen A) (hp : A ≠ univ) (hk : finrank ℝ E - 1 ≤ k) :
    Subsingleton ((singular _).group k A) := by
  obtain ⟨z,_,hz⟩ := Set.not_subset.mp
    (show ¬univ ⊆ A from fun h => hp (Subset.antisymm (subset_univ A) h))
  obtain ⟨d,hd,e,he⟩ := sphere_chart z
  have hPole : e (sphereInfty _) ∉ A := by rw [he]; exact hz
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin d)) ≤ k := by
    rw [finrank_euclideanSpace_fin]; omega
  exact ModuleCat.isZero_iff_subsingleton.mp <| isZero_reducedSingularHomology_real_of_rat
    ((rational_open_upper (chartSet_open e ho) hdim).of_iso (chartIso e ratMod hPole k).symm)

/-- A connected complement kills one more degree. This applies equally
to unit spheres of linear subspaces. -/
theorem singular_sphere_top (ho : IsOpen A) (hc : _root_.IsConnected Aᶜ)
    (hk : finrank ℝ E - 2 ≤ k) : Subsingleton ((singular _).group k A) := by
  obtain ⟨z,hz⟩ := hc.nonempty
  by_cases h : finrank ℝ E - 1 ≤ k
  · exact singular_sphere_upper ho (fun he => hz (he.symm ▸ mem_univ _)) h
  obtain ⟨d,hd,e,he⟩ := sphere_chart z
  have hPole : e (sphereInfty _) ∉ A := by rw [he]; exact hz
  have hdim : 1 + k = finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]; omega
  have hconn : _root_.IsConnected (closedCompactify _ (chartSet e A)ᶜ) := by
    rw [chart_complement e hPole]
    exact e.isConnected_preimage.mpr hc
  exact ModuleCat.isZero_iff_subsingleton.mp <| isZero_reducedSingularHomology_real_of_rat
    ((rational_open_penultimate (chartSet_open e ho) hconn hdim).of_iso
      (chartIso e ratMod hPole k).symm)

end Dar.Vanishing
