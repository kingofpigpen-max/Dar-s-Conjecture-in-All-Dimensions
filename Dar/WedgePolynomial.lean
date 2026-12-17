module

public import Dar.WedgeOrder
public import TauCeti.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

/-!
# The determinant polynomial

The coefficients are traces on exterior powers. The product of
two positive operators need not be symmetric, but the cyclic
identities for the determinant and the trace reduce it to a
positive operator of the same dimension.
-/

open LinearMap Set exteriorPower
open scoped RealInnerProductSpace

namespace Dar.Wedge

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {k : ℕ}
  {ι : Type*} [Fintype ι] [LinearOrder ι]
  {A B : V →ₗ[ℝ] V}

open PowerGap

private theorem expand {m : ℕ} (a : Fin m → ℝ) (t : ℝ) :
    ∏ i, (1 + t*a i) = ∑ d ∈ Finset.range (m+1),
      t^d * ∑ s : powersetCard (Fin m) d, ∏ i ∈ s.val, a i := by
  rw [Finset.prod_one_add,Finset.sum_powerset,Finset.card_univ,Fintype.card_fin]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun s _ => s.val) ?_ ?_ ?_ ?_
  · intro s _
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,s.property⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · exact fun x hx => ⟨⟨x,(Finset.mem_powersetCard.mp hx).2⟩,Finset.mem_univ _,rfl⟩
  · intro s _
    rw [Finset.prod_mul_distrib,Finset.prod_const,show s.val.card = d from s.property]

theorem positive_polynomial (hA : A.IsPositive) (t : ℝ) :
    LinearMap.det (1+t • A) = ∑ d ∈ Finset.range (Module.finrank ℝ V + 1),
      t^d * LinearMap.trace ℝ _ (exteriorPower.map d A) := by
  let e := (basis hA).toBasis
  have h (i) : A (e i) = eig hA i • e i := hA.isSymmetric.apply_eigenvectorBasis rfl i
  have he : toMatrix e e (1+t • A) = Matrix.diagonal (fun i => 1 + t * eig hA i) := by
    rw [map_add,toMatrix_one,map_smul]
    have hd : toMatrix e e A = Matrix.diagonal (eig hA) := by
      simpa only [Function.comp_def,RCLike.ofReal_real_eq_id,id_eq] using
        hA.isSymmetric.toMatrix_eigenvectorBasis rfl
    rw [hd]
    ext i j
    by_cases hi : i = j <;> simp [hi]
  rw [← det_toMatrix e,he,Matrix.det_diagonal,expand]
  exact Finset.sum_congr rfl fun d _ => by
    rw [e.trace_map_exteriorPower_of_apply A (eig hA) d h]

theorem positive_det (hA : A.IsPositive) {t : ℝ} (ht : 0 ≤ t) :
    0 < LinearMap.det (1+t • A) := by
  have h := positive_polynomial hA t
  have he (i) : A ((basis hA).toBasis i) = eig hA i • (basis hA).toBasis i :=
    hA.isSymmetric.apply_eigenvectorBasis rfl i
  simp_rw [(basis hA).toBasis.trace_map_exteriorPower_of_apply A (eig hA) _ he] at h
  rw [← expand] at h
  rw [h]
  exact Finset.prod_pos fun i _ => add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg ht (eig_nonneg hA i))

theorem cyclic_det (A B : V →ₗ[ℝ] V) (t : ℝ) :
    LinearMap.det (1+t • (A ∘ₗ B)) = LinearMap.det (1+t • (B ∘ₗ A)) := by
  let e := Module.finBasis ℝ V
  rw [← det_toMatrix e,← det_toMatrix e,map_add,map_add,toMatrix_one,map_smul,map_smul,
    toMatrix_comp e e e,toMatrix_comp e e e,← smul_mul_assoc,← mul_smul_comm,
    Matrix.det_one_add_mul_comm]

end Dar.Wedge
