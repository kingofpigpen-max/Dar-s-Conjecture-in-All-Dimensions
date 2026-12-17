module

public import Dar.WedgePolynomial

@[expose] public section

/-!
# Exterior coefficients of the area multiplier

A cyclic permutation turns the product of the radius and shape
operators into a positive operator. The resulting determinant has
a fixed sign for all nonnegative offsets.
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

private theorem factor (hA : A.IsPositive) : ∃ S : V →ₗ[ℝ] V, A = adjoint S ∘ₗ S := by
  let S := root hA
  refine ⟨S,?_⟩
  have he (x : V) : ⟪A x,x⟫ = ⟪(LinearMap.id (R := ℝ)) (S x),S x⟫ := by
    rw [id_apply,real_inner_self_eq_norm_sq]
    exact (project_norm hA x).symm
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [LinearMap.comp_apply,adjoint_inner_left]
  exact polarized S _ hA.isSymmetric LinearMap.IsSymmetric.id he x y

theorem multiplier (hA : A.IsPositive) (hB : B.IsPositive) {t : ℝ} (ht : 0 ≤ t) :
    |LinearMap.det (1+t • (A ∘ₗ B))| =
      ∑ k ∈ Finset.range (Module.finrank ℝ V + 1), t^k *
        LinearMap.trace ℝ _ (exteriorPower.map k A ∘ₗ exteriorPower.map k B) := by
  obtain ⟨S,rfl⟩ := factor hA
  have hd : (S ∘ₗ B ∘ₗ adjoint S).IsPositive := by
    simpa only [adjoint_adjoint] using hB.adjoint_conj (adjoint S)
  rw [LinearMap.comp_assoc,cyclic_det,LinearMap.comp_assoc,abs_of_pos (positive_det hd ht),
    positive_polynomial hd]
  apply Finset.sum_congr rfl
  intro k _
  simp only [exteriorPower.map_comp,LinearMap.comp_assoc]
  congr 1
  exact trace_mul_comm ℝ (exteriorPower.map k S ∘ₗ exteriorPower.map k B) (exteriorPower.map k (adjoint S))

end Dar.Wedge
