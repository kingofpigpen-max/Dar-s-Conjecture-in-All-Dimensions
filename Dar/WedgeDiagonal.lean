module

public import Dar.WedgeCongruence

@[expose] public section

/-!
# Simultaneous coordinates for exterior powers

Pull back the coordinates in the exterior basis. A diagonal entry
in degree k is the product of the k entries indexed by that vector.
-/

open LinearMap Set exteriorPower
open scoped RealInnerProductSpace

namespace Dar.Wedge

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {k : ℕ}
  {ι : Type*} [Fintype ι] [LinearOrder ι]
  {A B : V →ₗ[ℝ] V}


noncomputable def entry (a : ι → ℝ) (I : powersetCard ι k) : ℝ :=
  ∏ i, a (powersetCard.ofFinEmbEquiv.symm I i)

omit [Fintype ι] in
theorem entry_nonneg {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (I : powersetCard ι k) :
    0 ≤ entry a I := Finset.prod_nonneg (fun _ _ => ha _)

noncomputable abbrev frame (ι : Type*) [Fintype ι] [LinearOrder ι] (k : ℕ) :=
  (EuclideanSpace.basisFun ι ℝ).exteriorPower k

theorem frame_eq (I : powersetCard ι k) :
    frame ι k I = ιMulti_family ℝ k (EuclideanSpace.basisFun ι ℝ) I := by
  rw [← OrthonormalBasis.coe_toBasis,frame,OrthonormalBasis.toBasis_exteriorPower,
    exteriorPower.coe_basis,OrthonormalBasis.coe_toBasis]

theorem diagonal_frame (a : ι → ℝ) (I : powersetCard ι k) :
    exteriorPower.map k (diagonal a) (frame ι k I) = entry a I • frame ι k I := by
  rw [frame_eq,ιMulti_family,map_apply_ιMulti]
  simp only [Function.comp_def,diagonal_basis]
  rw [AlternatingMap.map_smul_univ]
  rfl

theorem diagonal_value (a : ι → ℝ) (x : ⋀[ℝ]^k (EuclideanSpace ℝ ι)) :
    ⟪exteriorPower.map k (diagonal a) x,x⟫ =
      ∑ I, ((frame ι k).repr x I)^2 * entry a I := by
  have he := congrArg (fun z => ⟪exteriorPower.map k (diagonal a) z,x⟫) ((frame ι k).sum_repr x)
  dsimp only at he
  rw [← he]
  rw [map_sum,sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  erw [map_smul,diagonal_frame,real_inner_smul_left,real_inner_smul_left,
    ← (frame ι k).repr_apply_apply]
  ring

noncomputable def coords (k : ℕ) (T : V →ₗ[ℝ] EuclideanSpace ℝ ι) :
    ⋀[ℝ]^k V →ₗ[ℝ] EuclideanSpace ℝ (powersetCard ι k) :=
  (frame ι k).repr.toLinearEquiv.toLinearMap ∘ₗ exteriorPower.map k T

omit [FiniteDimensional ℝ V] in
theorem coords_surj (k : ℕ) {T : V →ₗ[ℝ] EuclideanSpace ℝ ι} (hT : Function.Surjective T) :
    Function.Surjective (coords k T) :=
  (frame ι k).repr.surjective.comp (exteriorPower.map_surjective hT)

theorem expression (hA : A.IsSymmetric) {T : V →ₗ[ℝ] EuclideanSpace ℝ ι}
    {a : ι → ℝ} (h : ∀ x, ⟪A x,x⟫ = ∑ i, (T x i)^2 * a i) (x : ⋀[ℝ]^k V) :
    ⟪exteriorPower.map k A x,x⟫ = ∑ I, (coords k T x I)^2 * entry a I := by
  have h' (x) : ⟪A x,x⟫ = ⟪diagonal a (T x),T x⟫ := by
    rw [h,diagonal_inner]
    simp only [sq]
  rw [congruence T (diagonal a) (polarized T _ hA (diagonal_symm a) h'),diagonal_value]
  rfl

end Dar.Wedge
