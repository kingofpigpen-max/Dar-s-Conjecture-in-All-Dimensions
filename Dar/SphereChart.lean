module

public import Dar.Singular
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

@[expose] public section

/-!
# Charts for the homology of a proper open subset of the sphere

An orthogonal reflection lets us choose the point at infinity outside
the open set. The same chart can be used for any number of nested subsets
that omit this point.
-/

open CategoryTheory Limits TauCeti Set Topology Metric Module

namespace Dar.Vanishing

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The restriction of a linear isometry to the unit sphere. -/
def sphereIsometry (e : E ≃ₗᵢ[ℝ] E) : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 :=
  e.toHomeomorph.subtype (fun x => by
    change x ∈ sphere (0 : E) 1 ↔ e x ∈ sphere (0 : E) 1
    rw [mem_sphere,mem_sphere,dist_zero_right,dist_zero_right,e.norm_map])

/-- Choose a prescribed image of one point without changing the source
of the parametrization. -/
theorem change_pole {X : Type} [TopologicalSpace X] (f : X ≃ₜ sphere (0 : E) 1)
    (x : X) (z : sphere (0 : E) 1) :
    ∃ g : X ≃ₜ sphere (0 : E) 1, g x = z := by
  let e := (ℝ ∙ ((f x).val - z.val))ᗮ.reflection
  refine ⟨f.trans (sphereIsometry e),Subtype.ext ?_⟩
  change e (f x).val = z.val
  exact Submodule.reflection_sub (by simp)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A compactification identified with a model sphere may be parametrized
in any real inner product space of the prescribed dimension. -/
def sphereParametrization [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X]
    (e : X ≃ₜ TopCat.sphere.{0} (finrank ℝ F)) (hd : finrank ℝ E = finrank ℝ F + 1) :
    X ≃ₜ sphere (0 : E) 1 :=
  (e.trans (diskBoundaryHomeomorph (finrank ℝ F + 1))).trans
    (sphereHomeomorphOfFinrankEq (by simp [hd]))

/-- A homeomorphism onto the sphere of positive dimension gives
connectedness of the source. -/
theorem connected_of_sphereParametrization {X : Type} [TopologicalSpace X]
    (e : X ≃ₜ sphere (0 : E) 1) (hd : 1 < finrank ℝ E) : _root_.IsConnected (univ : Set X) := by
  have h := isConnected_sphere (one_lt_rank_of_one_lt_finrank hd) (0 : E) zero_le_one
  let : ConnectedSpace (sphere (0 : E) 1) := isConnected_iff_connectedSpace.mp h
  simpa only [image_univ,e.symm.surjective.range_eq] using
    isConnected_univ.image e.symm e.symm.continuous.continuousOn

theorem locallyPathConnected_of_sphereParametrization {X : Type} [TopologicalSpace X]
    (e : X ≃ₜ sphere (0 : E) 1) {d : ℕ} (hd : finrank ℝ E = d + 1) :
    LocallyPathConnectedSpace X := by
  let : Fact (finrank ℝ E = d + 1) := ⟨hd⟩
  let : LocallyPathConnectedSpace (sphere (0 : E) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin d)) _
  exact e.symm.locallyPathConnectedSpace

/-- Degree zero in a pair vanishes if the larger space is path connected
and the smaller space is nonempty. -/
theorem relative_zero_of_pathConnected {k : Type} [Ring k] (P : TopPair.{0})
    [PathConnectedSpace P.fst] [Nonempty P.snd] (R : ModuleCat.{0} k) :
    IsZero (P.singularHomology R 0) := by
  obtain ⟨y⟩ := ‹Nonempty P.snd›
  refine IsZero.of_epi_eq_zero (P.singularHomologyπ R 0)
    (singularHomology₀_hom_ext (X := P.fst) R (f := P.singularHomologyπ R 0)
      (g := 0) fun x => ?_)
  rw [comp_zero,singularHomology₀Section_eq_of_pathConnectedSpace R x (P.map y)]
  exact TopPair.singularHomology₀Section_comp_singularHomologyπ P R y

/-- The inverse image of a set in the range of an embedding is homeomorphic
to that set. -/
def restrictChart {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {j : X → Y}
    (hj : IsEmbedding j) {U : Set Y} (h : U ⊆ range j) : ↥(j ⁻¹' U) ≃ₜ U :=
  (hj.homeomorphImage _).trans (Homeomorph.setCongr (image_preimage_eq_of_subset h))

theorem restrictChart_apply {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {j : X → Y}
    (hj : IsEmbedding j) {U : Set Y} (h : U ⊆ range j) (x : ↥(j ⁻¹' U)) :
    (restrictChart hj h x).val = j x.val := rfl

end

end Dar.Vanishing
