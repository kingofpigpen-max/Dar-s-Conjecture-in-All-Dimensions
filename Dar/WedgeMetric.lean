module

public import Dar.WedgePolynomial

@[expose] public section

/-!
# Exterior comparison under a change of metric

Factoring A as S* S reduces the comparison to the eigenvalues
of 1 + S B S*. Each is at least one, so a product indexed by any
exterior basis vector is bounded by the full determinant.
-/

open LinearMap Set exteriorPower
open scoped RealInnerProductSpace

namespace Dar.Wedge

open PowerGap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {A B C : V →ₗ[ℝ] V}

private theorem metric_factor (hA : A.IsPositive) : ∃ S : V →ₗ[ℝ] V, A = adjoint S ∘ₗ S := by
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

private theorem metric_cyclic (S B : V →ₗ[ℝ] V) :
    LinearMap.det (1+B ∘ₗ (adjoint S ∘ₗ S)) = LinearMap.det (1+S ∘ₗ B ∘ₗ adjoint S) := by
  simpa only [LinearMap.comp_assoc,one_smul] using cyclic_det (B ∘ₗ adjoint S) S 1

theorem metric_det (hA : A.IsPositive) (hB : B.IsPositive) :
    0 < LinearMap.det (1+B ∘ₗ A) := by
  obtain ⟨S,rfl⟩ := metric_factor hA
  have hd : (S ∘ₗ B ∘ₗ adjoint S).IsPositive := by
    simpa only [adjoint_adjoint] using hB.adjoint_conj (adjoint S)
  rw [metric_cyclic]
  simpa only [one_smul] using positive_det hd (show (0:ℝ) ≤ 1 from zero_le_one)

private theorem det_product (hA : A.IsPositive) :
    LinearMap.det (1+A) = ∏ i, (1 + eig hA i) := by
  let e := (basis hA).toBasis
  have he : toMatrix e e (1+A) = Matrix.diagonal (fun i => 1 + eig hA i) := by
    rw [map_add,toMatrix_one]
    have hd : toMatrix e e A = Matrix.diagonal (eig hA) := by
      simpa only [Function.comp_def,RCLike.ofReal_real_eq_id,id_eq] using
        hA.isSymmetric.toMatrix_eigenvectorBasis rfl
    rw [hd]
    ext i j
    by_cases hi : i = j <;> simp [hi]
  rw [← det_toMatrix e,he,Matrix.det_diagonal]

private theorem entry_bound {ι : Type*} [Fintype ι] [LinearOrder ι] {a : ι → ℝ}
    (ha : ∀ i, 1 ≤ a i) {k : ℕ} (I : powersetCard ι k) :
    1 ≤ (∏ i, a i) * entry (fun j => (a j)⁻¹) I := by
  let f := powersetCard.ofFinEmbEquiv.symm I
  let s := Finset.univ.image f
  have he : (∏ i ∈ s, a i) = ∏ j, a (f j) := Finset.prod_image f.injective.injOn
  have h : 1 ≤ ∏ i ∈ sᶜ, a i := by
    simpa using Finset.prod_le_prod₀ (s := sᶜ) (f := fun _ => (1:ℝ)) (g := a)
      (fun _ _ => zero_le_one) (fun i _ => ha i)
  have hp : 0 < ∏ i ∈ s, a i := Finset.prod_pos fun i _ => zero_lt_one.trans_le (ha i)
  change 1 ≤ (∏ i, a i) * (∏ j, (a (f j))⁻¹)
  rw [← Finset.prod_mul_prod_compl s,Finset.prod_inv_distrib,← he,mul_comm _ (∏ i ∈ sᶜ, a i),
    mul_assoc,mul_inv_cancel₀ hp.ne',mul_one]
  exact h

theorem metric (hA : A.IsPositive) (hB : B.IsPositive) (hC : C.IsPositive)
    (he : C ∘ₗ (1+B ∘ₗ A) = A) (k : ℕ) (x : ⋀[ℝ]^k V) :
    ⟪exteriorPower.map k A x,x⟫ ≤ |LinearMap.det (1+B ∘ₗ A)| * ⟪exteriorPower.map k C x,x⟫ := by
  have hp := metric_det hA hB
  obtain ⟨S,rfl⟩ := metric_factor hA
  let D := S ∘ₗ B ∘ₗ adjoint S
  have hd : D.IsPositive := by simpa only [adjoint_adjoint] using hB.adjoint_conj (adjoint S)
  let e := basis hd
  let a := fun i => 1 + eig hd i
  let Q := 1+B ∘ₗ (adjoint S ∘ₗ S)
  let T := e.repr.toLinearEquiv.toLinearMap ∘ₗ S
  have ha (i) : 1 ≤ a i := le_add_of_nonneg_right (eig_nonneg hd i)
  have hT (y : V) (i) : T y i = ⟪S y,e i⟫ := by
    change e.repr (S y) i = _
    rw [e.repr_apply_apply,real_inner_comm]
  have hQ (y : V) : S (Q y) = S y + D (S y) := by
    change S (y + B (adjoint S (S y))) = _
    rw [map_add]; rfl
  have hTQ (y : V) (i) : T (Q y) i = a i*T y i := by
    rw [hT,hT,hQ,inner_add_left,hd.isSymmetric (S y) (e i),
      show D (e i) = eig hd i • e i from hd.isSymmetric.apply_eigenvectorBasis rfl i,
      real_inner_smul_right]
    simp only [a,add_mul,one_mul]
  have hsur : Function.Surjective Q :=
    ((Module.End.isUnit_iff Q).mp ((LinearMap.isUnit_iff_isUnit_det Q).mpr
      (isUnit_iff_ne_zero.mpr hp.ne'))).2
  have hA' (y) : ⟪(adjoint S ∘ₗ S) y,y⟫ = ∑ i,(T y i)^2*1 := by
    simp_rw [hT,mul_one,e.sum_sq_inner_left,LinearMap.comp_apply,adjoint_inner_left,
      real_inner_self_eq_norm_sq]
  have hC' (z) : ⟪C z,z⟫ = ∑ i,(T z i)^2*(a i)⁻¹ := by
    obtain ⟨y,rfl⟩ := hsur z
    have he' : C (Q y) = adjoint S (S y) := DFunLike.congr_fun he y
    rw [he',adjoint_inner_left,← e.sum_inner_mul_inner (S y) (S (Q y))]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm (S (Q y)) (e i),← hT,← hT,hTQ]
    have hl : 0 < a i := zero_lt_one.trans_le (ha i)
    field_simp
  rw [expression hA.isSymmetric hA',expression hC.isSymmetric hC',abs_of_pos hp,
    metric_cyclic,det_product hd,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro I _
  rw [mul_left_comm (∏ i, (1 + eig hd i))]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa only [show entry (fun _ => (1:ℝ)) I = 1 from by simp [entry]] using entry_bound ha I

end Dar.Wedge
