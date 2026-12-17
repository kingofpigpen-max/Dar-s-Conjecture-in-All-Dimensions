module

public import Dar.SphereDuality

@[expose] public section

/-!
# The shift in degree under retraction of the complements

The two homology degrees give the same degree of neighborhood
cohomology. This identifies the map of the restricted levels with the
map of the whole levels, with a shift by the codimension.
-/

open CategoryTheory TauCeti AlgebraicGeometry Set Topology Metric Module

namespace Dar.Vanishing

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

section Image

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A B D : Set X} {j : C(Y,X)}

/-- A restricted level, written as a subset of the smaller sphere or
as an intersection in the larger one. -/
noncomputable def restrictionHomeo (hj : IsEmbedding j) (hD : range j = D) (A : Set X) :
    ↥(j ⁻¹' A) ≃ₜ ↥(A ∩ D) :=
  (hj.homeomorphImage _).trans <| Homeomorph.setCongr (by
    rw [image_preimage_eq_inter_range,hD])

theorem proper_preimage (hD : range j = D) (hp : ¬D ⊆ A) : j ⁻¹' A ≠ univ := by
  intro h
  apply hp
  rw [← hD]
  rintro _ ⟨y,rfl⟩
  exact (show y ∈ j ⁻¹' A from h.symm ▸ mem_univ y)

theorem restrictionSquare (hj : IsEmbedding j) (hD : range j = D) (i : A ⊆ B)
    {R : Type} [Ring R] (M : ModuleCat.{0} R) (k : ℕ) :
    SquareIso (inclusionMap M k (show j ⁻¹' A ⊆ j ⁻¹' B from preimage_mono i))
      (inclusionMap M k (inter_subset_inter_left D i)) :=
  inclusionSquare _ _ (restrictionHomeo hj hD A) (restrictionHomeo hj hD B)
    (fun _ => rfl) M k

end Image

variable (j : C(↥(sphere (0 : F) 1),↥(sphere (0 : E) 1)))
variable {A B D : Set ↥(sphere (0 : E) 1)}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Upper degrees of a proper open part of a subsphere, in ambient
coordinates. -/
theorem singular_sphere_upper_image (hj : IsEmbedding j) (hD : range j = D) (hoA : IsOpen A)
    (hp : ¬D ⊆ A) {k : ℕ} (hk : finrank ℝ F - 1 ≤ k) :
    Subsingleton ((singular _).group k (A ∩ D)) := by
  have h₀ := singular_sphere_upper (hoA.preimage j.continuous) (proper_preimage hD hp) hk
  let e : TopCat.of ↥(j ⁻¹' A) ≅ TopCat.of ↥(A ∩ D) :=
    TopCat.isoOfHomeo (restrictionHomeo hj hD A)
  have hz : Limits.IsZero ((singularFunctor k).obj (TopCat.of ↥(j ⁻¹' A))) :=
    ModuleCat.isZero_iff_subsingleton.mpr h₀
  exact ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso ((singularFunctor k).mapIso e).symm)

/-- The square with rational coefficients, before extension of scalars. -/
theorem rational_shift (i : A ⊆ B) (hoA : IsOpen A) (hoB : IsOpen B)
    (hp : j ⁻¹' B ≠ univ) (hA : NearRetract j Aᶜ) (hB : NearRetract j Bᶜ)
    (hd : finrank ℝ F ≤ finrank ℝ E) (k : ℕ) (hk : k < finrank ℝ F - 1) :
    SquareIso (inclusionMap ratMod k (show j ⁻¹' A ⊆ j ⁻¹' B from preimage_mono i))
      (inclusionMap ratMod (k + (finrank ℝ E - finrank ℝ F)) i) := by
  obtain ⟨z,_,hz⟩ := Set.not_subset.mp
    (show ¬univ ⊆ j ⁻¹' B from fun h => hp (Subset.antisymm (subset_univ _) h))
  let p := finrank ℝ F - 2 - k
  let l := k + (finrank ℝ E - finrank ℝ F)
  have hpF : p + 2 + k = finrank ℝ F := by unfold p; omega
  have hpE : p + 2 + l = finrank ℝ E := by unfold p l; omega
  have h₁ := sphere_duality (preimage_mono (f := j) i) (hoA.preimage j.continuous)
    (hoB.preimage j.continuous) hz hpF
  have h₂ := complementSquare j i hoA hoB hA hB z p
  have h₃ := sphere_duality i hoA hoB (show j z ∉ B from hz) hpE
  exact (h₁.symm.trans h₂.symm).trans h₃

/-- Real reduced homology of the two preimages and the two original
open sets, compatibly with inclusion. -/
theorem singular_shift (i : A ⊆ B) (hoA : IsOpen A) (hoB : IsOpen B)
    (hp : j ⁻¹' B ≠ univ) (hA : NearRetract j Aᶜ) (hB : NearRetract j Bᶜ)
    (hd : finrank ℝ F ≤ finrank ℝ E) (k : ℕ) (hk : k < finrank ℝ F - 1) :
    ∃ u : (singular _).group k (j ⁻¹' A) ≃ₗ[ℝ]
        (singular _).group (k + (finrank ℝ E - finrank ℝ F)) A,
    ∃ v : (singular _).group k (j ⁻¹' B) ≃ₗ[ℝ]
        (singular _).group (k + (finrank ℝ E - finrank ℝ F)) B,
    ∀ x, v ((singular _).induced k (preimage_mono i) x) =
      (singular _).induced (k + (finrank ℝ E - finrank ℝ F)) i (u x) :=
  (rational_shift j i hoA hoB hp hA hB hd k hk).toReal.linearEquiv

/-- The same statement in the coordinates of the ambient sphere. -/
theorem singular_shift_image (hj : IsEmbedding j) (hD : range j = D)
    (i : A ⊆ B) (hoA : IsOpen A) (hoB : IsOpen B) (hp : ¬D ⊆ B)
    (hA : NearRetract j Aᶜ) (hB : NearRetract j Bᶜ)
    (hd : finrank ℝ F ≤ finrank ℝ E) (k : ℕ) (hk : k < finrank ℝ F - 1) :
    ∃ u : (singular _).group k (A ∩ D) ≃ₗ[ℝ]
        (singular _).group (k + (finrank ℝ E - finrank ℝ F)) A,
    ∃ v : (singular _).group k (B ∩ D) ≃ₗ[ℝ]
        (singular _).group (k + (finrank ℝ E - finrank ℝ F)) B,
    ∀ x, v ((singular _).induced k (inter_subset_inter_left D i) x) =
      (singular _).induced (k + (finrank ℝ E - finrank ℝ F)) i (u x) :=
  ((restrictionSquare hj hD i ratMod k).symm.trans
    (rational_shift j i hoA hoB (proper_preimage hD hp) hA hB hd k hk)).toReal.linearEquiv

end Dar.Vanishing
