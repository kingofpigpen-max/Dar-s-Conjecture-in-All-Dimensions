module

public import Dar.Vanishing
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

/-!
# Real reduced singular homology of the levels

The inclusions in `Vanishing.Homology` are the continuous inclusions of
subtypes. In degree zero we use the kernel of the augmentation. In
particular a connected open subset of the unit sphere has trivial
reduced homology in degree zero.
-/

open Set CategoryTheory TauCeti

namespace Dar.Vanishing

noncomputable section

/-- The real coefficient system for the level sets. -/
abbrev singularFunctor (k : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℝ :=
  reducedSingularHomologyFunctor (ModuleCat.of ℝ ℝ) k

abbrev singularGroup (k : ℕ) (X : Type) [TopologicalSpace X] :=
  ↥((singularFunctor k).obj (TopCat.of X))

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Map on reduced homology in degree k induced by a continuous map. -/
def singularMap (k : ℕ) (f : C(X,Y)) : singularGroup k X →ₗ[ℝ] singularGroup k Y :=
  ((singularFunctor k).map (TopCat.ofHom f)).hom

@[simp] theorem singularMap_id (k : ℕ) (X : Type) [TopologicalSpace X] :
    singularMap k (ContinuousMap.id X) = LinearMap.id := by
  change ((singularFunctor k).map (𝟙 (TopCat.of X))).hom = _
  rw [CategoryTheory.Functor.map_id,ModuleCat.hom_id]

theorem singularMap_comp (k : ℕ) (g : C(Y,Z)) (f : C(X,Y)) :
    singularMap k (g.comp f) = (singularMap k g).comp (singularMap k f) := by
  change ((singularFunctor k).map (TopCat.ofHom f ≫ TopCat.ofHom g)).hom = _
  rw [Functor.map_comp,ModuleCat.hom_comp]
  rfl

theorem singularMap_homotopic (k : ℕ) {f g : C(X,Y)} (h : f.Homotopic g) :
    singularMap k f = singularMap k g :=
  congrArg ModuleCat.Hom.hom (reducedSingularHomologyFunctor_map_eq_of_homotopy
    (ModuleCat.of ℝ ℝ) (f := TopCat.ofHom f) (g := TopCat.ofHom g) h.some k)

/-- Real reduced singular homology of every subset of X with its
subspace topology. -/
def singular (X : Type) [TopologicalSpace X] : Homology.{0,0} X where
  group k U := singularGroup k U
  induced k _ _ i := singularMap k (ContinuousMap.inclusion i)
  identity k U := singularMap_id k U
  comp k _ _ _ i j x := LinearMap.congr_fun
    (singularMap_comp k (ContinuousMap.inclusion j) (ContinuousMap.inclusion i)).symm x

theorem singular_induced (k : ℕ) {A B : Set X} (i : A ⊆ B) :
    (singular X).induced k i = singularMap k (ContinuousMap.inclusion i) := rfl

/-- A left homotopy inverse of an inclusion yields a linear left inverse
in every degree. -/
theorem singular_induced_leftInverse (k : ℕ) {A B : Set X} (i : A ⊆ B) (p : C(↥B,↥A))
    (hp : (p.comp (ContinuousMap.inclusion i)).Homotopic (ContinuousMap.id A)) :
    Function.LeftInverse (singularMap k p) ((singular X).induced k i) := by
  have h := singularMap_homotopic k hp
  rw [singularMap_comp,singularMap_id] at h
  exact fun x => LinearMap.congr_fun h x

/-- Pushing a level into a smaller one by a homotopy within the larger
level proves surjectivity of the inclusion on homology. -/
theorem singular_induced_surjective (k : ℕ) {A B : Set X} (i : A ⊆ B) (p : C(↥B,↥A))
    (hp : ((ContinuousMap.inclusion i).comp p).Homotopic (ContinuousMap.id B)) :
    Function.Surjective ((singular X).induced k i) := by
  have h := singularMap_homotopic k hp
  rw [singularMap_comp,singularMap_id] at h
  exact fun x => ⟨singularMap k p x,LinearMap.congr_fun h x⟩

theorem singularGroup_zero (X : Type) [TopologicalSpace X] [PathConnectedSpace X] :
    Subsingleton (singularGroup 0 X) :=
  ModuleCat.isZero_iff_subsingleton.mp
    (isZero_reducedSingularHomologyFunctor_zero (ModuleCat.of ℝ ℝ) (TopCat.of X))

theorem singular_zero_of_pathConnected {A : Set X} (h : IsPathConnected A) :
    Subsingleton ((singular X).group 0 A) := by
  let := isPathConnected_iff_pathConnectedSpace.mp h
  exact singularGroup_zero A

theorem singular_zero_of_connected_open [LocallyPathConnectedSpace X] {A : Set X}
    (ho : IsOpen A) (hc : _root_.IsConnected A) : Subsingleton ((singular X).group 0 A) := by
  let := ho.locallyPathConnectedSpace
  let := isConnected_iff_connectedSpace.mp hc
  let : PathConnectedSpace A := PathConnectedSpace.of_locallyPathConnectedSpace
  exact singularGroup_zero A

theorem singular_zero_sphere {n : ℕ} {A : Set ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (ho : IsOpen A) (hc : _root_.IsConnected A) : Subsingleton ((singular _).group 0 A) := by
  cases n with
  | zero =>
    obtain ⟨x,_⟩ := hc.nonempty
    have hx := Metric.mem_sphere.mp x.property
    rw [Subsingleton.elim x.val 0,dist_self] at hx
    exact (zero_ne_one hx).elim
  | succ n =>
    let : LocallyPathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) _
    exact singular_zero_of_connected_open ho hc

end

end Dar.Vanishing
