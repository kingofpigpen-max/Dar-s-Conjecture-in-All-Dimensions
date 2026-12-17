module

public import Dar.Singular
public import PaperLib.Geometry.Manifold.DeRham.Comparison
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient

@[expose] public section

/-!
# Real periods on open manifolds

In positive degrees, evaluation of a de Rham class gives a functional
on real reduced singular homology. Naturality identifies restriction of
forms with precomposition by the inclusion map on homology. No compactness
or finite-dimensionality of the homology groups is needed.
-/

open CategoryTheory TauCeti Manifold.DeRham TopologicalSpace
open scoped Manifold ContDiff

namespace Dar.Vanishing

noncomputable section

section Kronecker

local notation "R₀" => ModuleCat.of ℝ ℝ
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Over the reals every linear functional on reduced homology of
positive degree is represented by a unique singular cohomology class. -/
def realKronecker (X : Type) [TopologicalSpace X] {k : ℕ} (hk : 1 ≤ k) :
    (TopCat.of X).singularCohomology R₀ ℝ R₀ k ≃ₗ[ℝ] Module.Dual ℝ (singularGroup k X) := by
  cases k with
  | zero => omega
  | succ n =>
    exact ((TopCat.of X).singularKroneckerEquivOfProjectiveHomology R₀ R₀ (n+1)).trans
      ((Linear.homCongr ℝ ((reducedSingularHomologySuccIso R₀ n).app
        (TopCat.of X)).symm (Iso.refl R₀)).trans ModuleCat.homLinearEquiv)

theorem realKronecker_naturality {k : ℕ} (hk : 1 ≤ k) (f : C(X,Y))
    (c : (TopCat.of Y).singularCohomology R₀ ℝ R₀ k) :
    realKronecker X hk ((TopCat.singularCohomologyMap (R := R₀) (k := ℝ) (M := R₀)
      (TopCat.ofHom f) k).hom c) = (realKronecker Y hk c).comp (singularMap k f) := by
  cases k with
  | zero => omega
  | succ n =>
    have hn := (reducedSingularHomologySuccIso R₀ n).hom.naturality (TopCat.ofHom f)
    simp only [realKronecker,LinearEquiv.trans_apply,Linear.homCongr_apply,
      Iso.symm_inv,Iso.refl_hom,Category.comp_id,TopCat.singularKroneckerEquivOfProjectiveHomology_apply]
    change (((reducedSingularHomologySuccIso R₀ n).hom.app (TopCat.of X)) ≫
      (TopCat.of X).singularKronecker ℝ (n+1)
        (TopCat.singularCohomologyMap (TopCat.ofHom f) (n+1) c)).hom = _
    rw [TopCat.singularKronecker_naturality,← Category.assoc,← hn,Category.assoc]
    rfl

end Kronecker

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {k : ℕ}

/-- De Rham classes as functionals on real reduced homology. -/
def deRhamDual (hk : 1 ≤ k) :
    deRhamCohomology I M k ≃ₗ[ℝ] Module.Dual ℝ (singularGroup k M) :=
  (deRhamCohomologyEquivSingular I M k).trans (realKronecker M hk)

/-- Period functional of a smooth closed form. -/
def periods (hk : 1 ≤ k) :
    closedForms I M k →ₗ[ℝ] Module.Dual ℝ (singularGroup k M) :=
  (deRhamDual I M hk).toLinearMap.comp (deRhamCohomology.mk I k)

theorem periods_surjective (hk : 1 ≤ k) : Function.Surjective (periods I M hk) :=
  (deRhamDual I M hk).surjective.comp (deRhamCohomology.mk_surjective I k)

theorem periods_eq_zero_iff (hk : 1 ≤ k) (η : closedForms I M k) :
    periods I M hk η = 0 ↔ η.val ∈ exactForms I M k := by
  change deRhamDual I M hk (deRhamCohomology.mk I k η) = 0 ↔ _
  rw [map_eq_zero_iff _ (deRhamDual I M hk).injective,deRhamCohomology.mk_eq_zero_iff]

variable {M}

theorem deRhamDual_naturality {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
    {X : Type} [TopologicalSpace X] [ChartedSpace H' X] [IsManifold J ∞ X]
    [T2Space X] [SigmaCompactSpace X] {f : M → X} (hf : ContMDiff I J ∞ f)
    (hk : 1 ≤ k) (c : deRhamCohomology J X k) :
    deRhamDual I M hk (deRhamCohomology.map f hf k c) =
      (deRhamDual J X hk c).comp (singularMap k ⟨f,hf.continuous⟩) := by
  simp only [deRhamDual,LinearEquiv.trans_apply,deRhamCohomologyEquivSingular_apply,
    deRhamSingularMap_naturality I J hf,realKronecker_naturality]

theorem periods_naturality {E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
    {X : Type} [TopologicalSpace X] [ChartedSpace H' X] [IsManifold J ∞ X]
    [T2Space X] [SigmaCompactSpace X] {f : M → X} (hf : ContMDiff I J ∞ f)
    (hk : 1 ≤ k) (η : closedForms J X k) :
    periods I M hk (closedForms.mpullback f hf k η) =
      (periods J X hk η).comp (singularMap k ⟨f,hf.continuous⟩) := by
  simpa only [periods,LinearMap.comp_apply,LinearEquiv.coe_coe,deRhamCohomology.map_mk] using
    deRhamDual_naturality I J hf hk (deRhamCohomology.mk J k η)

variable {A B : Opens M} [SigmaCompactSpace A] [SigmaCompactSpace B]

omit [SigmaCompactSpace M] in
/-- Restriction to an open subset agrees with the homology inclusion
used in the energy argument. -/
theorem periods_restrict (hk : 1 ≤ k) (i : A ≤ B) (η : closedForms I B k) :
    periods I A hk (closedForms.mpullback (Opens.inclusion i) (contMDiff_inclusion i) k η) =
      (periods I B hk η).comp ((singular M).induced k (show (A : Set M) ⊆ B from i)) :=
  periods_naturality I I (contMDiff_inclusion i) hk η

omit [SigmaCompactSpace M] in
/-- To exhibit the finite tests required in Appendix K it suffices to
treat smooth forms defined on a neighborhood of the closed level. -/
theorem testsNear_of_closedForms [SecondCountableTopology M] [LocallyCompactSpace M]
    (hk : 1 ≤ k) (E₀ : Energies (singularGroup k A))
    (ht : ∀ B : Opens M, ∀ j : closure (A : Set M) ⊆ B, ∀ η : closedForms I B k,
      E₀.HasTest (periods I A hk (closedForms.mpullback
        (Opens.inclusion (show A ≤ B from subset_closure.trans j))
        (contMDiff_inclusion _) k η))) :
    (singular M).TestsNear k (A : Set M) E₀ := by
  intro V hv j φ
  let B : Opens M := ⟨V,hv⟩
  obtain ⟨η,hη⟩ := periods_surjective I B hk φ
  have he := ht B j η
  rw [periods_restrict,hη] at he
  exact he

end

end Dar.Vanishing
