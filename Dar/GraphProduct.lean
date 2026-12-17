module

public import Dar.Singular
public import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic

@[expose] public section

/-!
# Projection with an acyclic factor

Naturality of the Künneth isomorphism shows that the projection
X × Y → X induces an isomorphism on real homology if Y is nonempty
and acyclic. No finiteness assumption on X or Y is required.
-/

open CategoryTheory Limits MonoidalCategory AlgebraicTopology TauCeti

namespace Dar.Vanishing.Graph

noncomputable section

abbrev coeff : ModuleCat.{0} ℝ := 𝟙_ (ModuleCat.{0} ℝ)

abbrev homology (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℝ :=
  (singularHomologyFunctor _ n).obj coeff

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem ordinary_zero (hy : ∀ k, Subsingleton (singularGroup k Y)) (k : ℕ) :
    IsZero ((homology (k+1)).obj (TopCat.of Y)) := by
  have h : IsZero ((reducedSingularHomologyFunctor coeff (k+1)).obj (TopCat.of Y)) :=
    ModuleCat.isZero_iff_subsingleton.mpr (hy _)
  rw [reducedSingularHomologyFunctor_succ] at h
  exact h

theorem acyclic_map_eq [Nonempty Y] (hy : ∀ k, Subsingleton (singularGroup k Y))
    (f g : TopCat.of Y ⟶ TopCat.of Y) (k : ℕ) :
    (homology k).map f = (homology k).map g := by
  cases k with
  | zero =>
    have hzero : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℝ ℝ) 0).obj
        (TopCat.of Y)) := ModuleCat.isZero_iff_subsingleton.mpr (hy 0)
    let : PathConnectedSpace (TopCat.of Y) :=
      pathConnectedSpace_of_isZero_reducedSingularHomologyFunctor_zero hzero
    rw [← cancel_mono ((TopCat.of Y).singularHomology₀ε coeff)]
    exact (singularHomologyMap_singularHomology₀ε coeff f).trans
      (singularHomologyMap_singularHomology₀ε coeff g).symm
  | succ n => exact (ordinary_zero hy n).eq_of_src _ _

/-- The map on the product depends only on the maps on homology of
the two factors. Here only the second map varies. -/
theorem product_map_eq (X : Type) [TopologicalSpace X] (f g : C(Y,Y))
    (he : ∀ k, (homology k).map (TopCat.ofHom f) = (homology k).map (TopCat.ofHom g))
    (n : ℕ) :
    (homology n).map (TopCat.ofHom ((ContinuousMap.id X).prodMap f)) =
      (homology n).map (TopCat.ofHom ((ContinuousMap.id X).prodMap g)) := by
  let X₀ := TopCat.of X
  let Y₀ := TopCat.of Y
  let T := (singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj (coeff ⊗ coeff)
  let e := ((singularHomologyFunctor (ModuleCat.{0} ℝ) n).mapIso (λ_ coeff)).app (X₀ ⊗ Y₀)
  let h (u : C(Y,Y)) := (𝟙 X₀ ⊗ₘ TopCat.ofHom u)
  have hfg : T.map (h f) = T.map (h g) := by
    apply (cancel_epi (TopCat.singularHomologyKunneth X₀ Y₀ coeff coeff n)).mp
    have hf := TopCat.singularHomologyKunneth_naturality (𝟙 X₀) (TopCat.ofHom f) coeff coeff n
    have hg := TopCat.singularHomologyKunneth_naturality (𝟙 X₀) (TopCat.ofHom g) coeff coeff n
    unfold homology at he
    simp_rw [he] at hf
    exact hf.symm.trans hg
  change (homology n).map (h f) = (homology n).map (h g)
  have hn (u : C(Y,Y)) : T.map (h u) ≫ e.hom = e.hom ≫ (homology n).map (h u) :=
    ((singularHomologyFunctor (ModuleCat.{0} ℝ) n).map (λ_ coeff).hom).naturality (h u)
  exact (cancel_epi e.hom).mp ((hn f).symm.trans ((congrArg (· ≫ e.hom) hfg).trans (hn g)))

theorem projection_iso (X : Type) [TopologicalSpace X] (y : Y)
    (hy : ∀ k, Subsingleton (singularGroup k Y)) (n : ℕ) :
    IsIso ((homology n).map (TopCat.ofHom (ContinuousMap.fst : C(X × Y,X)))) := by
  let : Nonempty Y := ⟨y⟩
  let i : C(X,X × Y) := ⟨fun x => (x,y),continuous_id.prodMk continuous_const⟩
  let f := ContinuousMap.const Y y
  have h := product_map_eq X f (ContinuousMap.id Y) (acyclic_map_eq hy _ _) n
  refine ⟨⟨(homology n).map (TopCat.ofHom i),?_,?_⟩⟩
  · rw [← CategoryTheory.Functor.map_comp,← (homology n).map_id]
    exact h
  · rw [← CategoryTheory.Functor.map_comp,← (homology n).map_id]
    rfl

end

end Dar.Vanishing.Graph
