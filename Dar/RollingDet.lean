module

public import Dar.Competitor
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section

/-!
# Lower bounds from a determinant comparison

An upper bound on a positive operator and a lower bound for its
determinant give a lower bound for every eigenvalue. Changing the
inner product by a positive definite operator gives the corresponding
relative inequality.
-/

open LinearMap
open scoped RealInnerProductSpace

namespace Dar.Rolling
open Competitor

variable {n : ℕ} {a b d : ℝ}

private theorem product_lower (ha : 0 < a) (f : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hu : ∀ i, a * f i ≤ 1)
    (hp : d ≤ ∏ i, f i) (i : Fin n) : d * a^(n-1) ≤ f i := by
  have he := Finset.prod_erase_mul Finset.univ f (Finset.mem_univ i)
  have h : (∏ j ∈ Finset.univ.erase i, f j) ≤ a⁻¹ ^ (n-1) := by
    have h' := Finset.prod_le_prod₀ (s := Finset.univ.erase i) (fun j _ => hf j)
      (g := fun _ => a⁻¹) (fun j _ => by simpa only [mul_one] using (le_inv_mul_iff₀ ha).mpr (hu j))
    simpa only [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin] using h'
  have h' := hp.trans (he.symm.le.trans (mul_le_mul_of_nonneg_right h (hf i)))
  rw [inv_pow,inv_mul_eq_div] at h'
  exact (le_div_iff₀ (pow_pos ha _)).mp h'

private theorem eigen_eq {A : E n →ₗ[ℝ] E n} (hA : A.IsSymmetric)
    (hd : Module.finrank ℝ (E n) = n) (i : Fin n) :
    ⟪A (hA.eigenvectorBasis hd i),hA.eigenvectorBasis hd i⟫ =
      hA.eigenvalues hd i := by
  rw [hA.apply_eigenvectorBasis,real_inner_smul_left,real_inner_self_eq_norm_sq,
    OrthonormalBasis.norm_eq_one,one_pow,mul_one]
  rfl

private theorem bounded_case {A : E n →ₗ[ℝ] E n} (hA : A.IsPositive)
    (ha : 0 < a) (hu : ∀ x, a * ⟪A x,x⟫ ≤ ‖x‖^2) (hdet : d ≤ A.det) (x : E n) :
    d * a^(n-1) * ‖x‖^2 ≤ ⟪A x,x⟫ := by
  have hd : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  let e := hA.isSymmetric.eigenvectorBasis hd
  let f := hA.isSymmetric.eigenvalues hd
  have hf (i : Fin n) : a * f i ≤ 1 := by
    simpa only [f,eigen_eq hA.isSymmetric hd,OrthonormalBasis.norm_eq_one,one_pow] using
      hu (hA.isSymmetric.eigenvectorBasis hd i)
  rw [hA.isSymmetric.det_eq_prod_eigenvalues hd] at hdet
  have hl := product_lower ha f (hA.nonneg_eigenvalues hd) hf hdet
  rw [← e.sum_inner_mul_inner (A x) x,← e.sum_sq_inner_left x,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hei : A (e i) = f i • e i := hA.isSymmetric.apply_eigenvectorBasis hd i
  rw [hA.isSymmetric x (e i),hei,real_inner_smul_right,real_inner_comm x (e i),
    mul_assoc (f i),← sq]
  exact mul_le_mul_of_nonneg_right (hl i) (sq_nonneg _)

private theorem change_basis {B : E n →ₗ[ℝ] E n} (hB : B.IsPositive)
    (hb : 0 < b) (hl : ∀ x, b * ‖x‖^2 ≤ ⟪B x,x⟫) :
    0 < B.det ∧ ∃ R : E n →ₗ[ℝ] E n, R.adjoint ∘ₗ B ∘ₗ R = LinearMap.id := by
  have hd : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  let e := hB.isSymmetric.eigenvectorBasis hd
  let f := hB.isSymmetric.eigenvalues hd
  have hf (i : Fin n) : 0 < f i := by
    apply hb.trans_le
    simpa only [f,eigen_eq hB.isSymmetric hd,OrthonormalBasis.norm_eq_one,one_pow,mul_one] using
      hl (hB.isSymmetric.eigenvectorBasis hd i)
  constructor
  · rw [hB.isSymmetric.det_eq_prod_eigenvalues hd]
    exact Finset.prod_pos fun i _ => hf i
  let r (i) := (Real.sqrt (f i))⁻¹
  let R : E n →ₗ[ℝ] E n := e.toBasis.constr ℝ (fun i => r i • e i)
  have hR (i) : R (e i) = r i • e i := e.toBasis.constr_basis ℝ _ i
  refine ⟨R,?_⟩
  apply e.toBasis.ext
  intro i
  change R.adjoint (B (R (e i))) = e i
  apply e.repr.injective
  apply PiLp.ext
  intro j
  have hei : B (e i) = f i • e i := hB.isSymmetric.apply_eigenvectorBasis hd i
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,
    adjoint_inner_right,hR,hR,map_smul,hei,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_right]
  by_cases hij : i = j
  · subst j
    unfold r
    rw [← mul_assoc,← mul_assoc,← sq,inv_pow,Real.sq_sqrt (hf i).le,
      inv_mul_cancel₀ (hf i).ne',one_mul]
  · rw [e.orthonormal.2 (Ne.symm hij)]
    simp

/-- Relative determinant comparison. In the coordinates in which B is
the identity each eigenvalue of A is bounded above by the reciprocal
of a. The product of all except one is bounded accordingly. -/
theorem det_compare (_hn : 0 < n) {A B : E n →L[ℝ] E n}
    (hA : A.IsPositive) (hB : B.IsPositive) {d a b : ℝ}
    (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (hle : ∀ x, a * ⟪A x,x⟫ ≤ ⟪B x,x⟫)
    (hl : ∀ x, b * ‖x‖^2 ≤ ⟪B x,x⟫)
    (hdet : d * B.det ≤ A.det) (x : E n) :
    d * a^(n-1) * b * ‖x‖^2 ≤ ⟪A x,x⟫ := by
  obtain ⟨hp,R,hR⟩ := change_basis hB.toLinearMap hb hl
  have hiso (v : E n) : ⟪B (R v),R v⟫ = ‖v‖^2 := by
    change ⟪B.toLinearMap (R v),R v⟫ = _
    rw [← adjoint_inner_left]
    change ⟪(R.adjoint ∘ₗ B.toLinearMap ∘ₗ R) v,v⟫ = _
    rw [hR,id_apply,real_inner_self_eq_norm_sq]
  have hsur : Function.Surjective R := by
    apply LinearMap.injective_iff_surjective.mp
    intro x y he
    rw [← show (LinearMap.id : E n →ₗ[ℝ] E n) x = x from rfl,
      ← show (LinearMap.id : E n →ₗ[ℝ] E n) y = y from rfl,← hR]
    simp only [comp_apply,he]
  let C := R.adjoint ∘ₗ A.toLinearMap ∘ₗ R
  have hC : C.IsPositive := hA.toLinearMap.adjoint_conj R
  have he (v : E n) : ⟪C v,v⟫ = ⟪A (R v),R v⟫ := adjoint_inner_left _ _ _
  have hu (v) : a * ⟪C v,v⟫ ≤ ‖v‖^2 := by rw [he,← hiso]; exact hle _
  have hdC : d ≤ C.det := by
    have heq : C.det * B.toLinearMap.det = A.toLinearMap.det := by
      have ht := congrArg LinearMap.det hR
      rw [det_comp,det_comp,det_id] at ht
      unfold C
      rw [det_comp,det_comp]
      linear_combination A.toLinearMap.det * ht
    exact le_of_mul_le_mul_right (hdet.trans_eq heq.symm) hp
  obtain ⟨v,rfl⟩ := hsur x
  rw [mul_assoc,← he]
  exact (mul_le_mul_of_nonneg_left ((hl (R v)).trans_eq (hiso v)) (by positivity)).trans
    (bounded_case hC ha hu hdC v)

end Dar.Rolling
