module

public import Dar.GraphProduct
public import PaperLib.AlgebraicTopology.SingularHomology.SphereDegree.CoeffChange
public import PaperLib.AlgebraicTopology.Sphere.Degree

@[expose] public section

/-!
# Detecting the integral degree with real coefficients

On a positive-dimensional sphere the top ordinary homology agrees with
the top reduced homology. On the standard sphere, change of coefficients
identifies the real degree with the image of the integral degree.
-/

open CategoryTheory Limits AlgebraicTopology TauCeti Metric Module

namespace Dar.Vanishing.Graph

noncomputable section

private theorem real_reduced_zero {n : ℕ} (hn : 0 < n) {X : TopCat.{0}}
    (g : X ⟶ X) (hg : (homology n).map g = 0) :
    (reducedSingularHomologyFunctor (ModuleCat.of ℝ ℝ) n).map g = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [reducedSingularHomologyFunctor_succ]
    exact hg

private theorem integral_reduced_zero {n : ℕ} (hn : 0 < n)
    (g : TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n) (hg : (homology n).map g = 0) :
    (reducedSingularHomologyFunctor (ModuleCat.of ℤ (ULift.{0} ℤ)) n).map g = 0 := by
  have hreal := real_reduced_zero hn g hg
  have hz : TauCeti.sphereDegree ℝ g.hom = 0 := by
    rw [sphereDegree_eq_reducedSingularHomologyTopCatSphereIso_apply]
    change (reducedSingularHomologyFunctor (ModuleCat.of ℝ ℝ) n).map (TopCat.ofHom g.hom) = 0 at hreal
    rw [hreal]
    simp
  rw [sphereDegree_eq_intCast, Int.cast_eq_zero] at hz
  have he := reducedSingularHomologyFunctor_map_topCatSphere_eq_zsmul
    (ModuleCat.of ℤ (ULift.{0} ℤ)) g.hom
  rw [hz, zero_smul] at he
  exact he

/-- A self-map of a positive-dimensional sphere acting trivially on top
real homology has integral mapping degree zero. -/
theorem degree_zero {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] (hd : 2 ≤ finrank ℝ V)
    (f : C(sphere (0 : V) 1, sphere (0 : V) 1))
    (h : (homology (finrank ℝ V - 1)).map (TopCat.ofHom f) = 0) :
    f.sphereDegree = 0 := by
  let n := finrank ℝ V - 1
  have hn : 0 < n := by unfold n; omega
  have hv : finrank ℝ V = n + 1 := by unfold n; omega
  have hef : finrank ℝ V = finrank ℝ (EuclideanSpace ℝ (ULift.{0} (Fin (n+1)))) :=
    hv.trans (TauCeti.finrank_euclideanSpace_ulift_fin.{0} (n+1)).symm
  let iso : TopCat.of (sphere (0 : V) 1) ≅ TopCat.sphere.{0} n :=
    TopCat.isoOfHomeo ((TauCeti.sphereHomeomorphOfFinrankEq hef).trans
      (TauCeti.diskBoundaryHomeomorph.{0} (n+1)).symm)
  let g := iso.inv ≫ TopCat.ofHom f ≫ iso.hom
  have hg : (homology n).map g = 0 := by
    unfold g
    rw [Functor.map_comp, Functor.map_comp]
    change (homology n).map (TopCat.ofHom f) = 0 at h
    rw [h, zero_comp, comp_zero]
  have hh := integral_reduced_zero hn g hg
  have he : TopCat.ofHom f = iso.hom ≫ g ≫ iso.inv := by simp [g]
  rw [ContinuousMap.sphereDegree_eq_iff f hv, zero_smul, he,
    Functor.map_comp, Functor.map_comp, hh, zero_comp, comp_zero]

end
end Dar.Vanishing.Graph
