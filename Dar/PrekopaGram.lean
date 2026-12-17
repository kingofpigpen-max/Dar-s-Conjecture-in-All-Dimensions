module

public import Dar.PrekopaProduct

@[expose] public section

/-!
# Complete positivity of the differential of an exterior power

For A = S* S and self-adjoint Dᵢ, form the maps
x ↦ (Sx, √t S A⁻¹Dᵢx). Their Gram matrix has entries
A + t DᵢA⁻¹Dⱼ. After taking exterior powers, subtract the common
first summand before pairing. The resulting positive block matrix
vanishes at zero, so its right derivative is positive.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Dar.Prekopa

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {A : Operator V} {k m : ℕ}

private theorem gram_bound (ha : A.IsPositive) (hp : Definite A)
    (D : Fin m → Operator V) (hs : ∀ i, (D i).toLinearMap.IsSymmetric)
    (v : Fin m → ↥(⋀[ℝ]^k V)) {t : ℝ} (ht : 0 ≤ t) :
    (∑ i, ∑ j, ⟪wedge k A (v j),v i⟫) ≤
      ∑ i, ∑ j, ⟪wedge k (A+t • (D i * Ring.inverse A * D j)) (v j),v i⟫ := by
  obtain ⟨S,hS⟩ := factor ha
  let U := WithLp 2 (V × V)
  let lift := (WithLp.linearEquiv 2 ℝ (V × V)).symm.toLinearMap
  let T : V →ₗ[ℝ] U := lift ∘ₗ S.prod 0
  let B (i) : V →ₗ[ℝ] V := (Ring.inverse A * D i).toLinearMap
  let F (i) : V →ₗ[ℝ] U := lift ∘ₗ S.prod (Real.sqrt t • (S ∘ₗ B i))
  have hB (i) (x) : A (B i x) = D i x := hp.inverse_apply _
  have hg (i j) (x y) :
      ⟪(A+t • (D i * Ring.inverse A * D j)) x,y⟫ = ⟪F j x,F i y⟫ := by
    rw [WithLp.prod_inner_apply]
    change ⟪(A+t • (D i * Ring.inverse A * D j)) x,y⟫ =
      ⟪S x,S y⟫ + ⟪Real.sqrt t • S (B j x),Real.sqrt t • S (B i y)⟫
    rw [add_apply,smul_apply,inner_add_left,real_inner_smul_left,hS x y,real_inner_smul_left,
      real_inner_smul_right,← mul_assoc,Real.mul_self_sqrt ht,← hS (B j x) (B i y),
      show ⟪A (B j x),B i y⟫ = ⟪B j x,A (B i y)⟫ from ha.isSymmetric _ _,hB]
    exact congrArg (⟪S x,S y⟫ + ·) (congrArg (t * ·) (hs i (B j x) y))
  have hg₁ (j) (x y) : ⟪A x,y⟫ = ⟪F j x,T y⟫ := by
    rw [WithLp.prod_inner_apply]
    change _ = ⟪S x,S y⟫ + ⟪Real.sqrt t • S (B j x),(0 : V)⟫
    rw [inner_zero_right,add_zero,hS]
  have hg₂ (i) (x y) : ⟪A x,y⟫ = ⟪T x,F i y⟫ := by
    rw [WithLp.prod_inner_apply]
    change _ = ⟪S x,S y⟫ + ⟪(0 : V),Real.sqrt t • S (B i y)⟫
    rw [inner_zero_left,add_zero,hS]
  have hg₀ (x y) : ⟪A x,y⟫ = ⟪T x,T y⟫ := by
    rw [WithLp.prod_inner_apply]
    change _ = ⟪S x,S y⟫ + ⟪(0 : V),(0 : V)⟫
    rw [inner_zero_left,add_zero,hS]
  let z (i) := exteriorPower.map k (F i) (v i) - exteriorPower.map k T (v i)
  have he (i j) :
      ⟪wedge k (A+t • (D i * Ring.inverse A * D j)) (v j),v i⟫ - ⟪wedge k A (v j),v i⟫ =
        ⟪z j,z i⟫ := by
    unfold z
    rw [inner_sub_left,inner_sub_right,inner_sub_right,← wedge_gram _ _ (hg i j),
      ← wedge_gram _ _ (hg₁ j),← wedge_gram _ _ (hg₂ i),← wedge_gram _ _ hg₀,
      sub_self,sub_zero]
  rw [← sub_nonneg]
  simp_rw [← Finset.sum_sub_distrib,he,← sum_inner,← inner_sum,real_inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem derivative_gram (ha : A.IsPositive) (hp : Definite A)
    (D : Fin m → Operator V) (hs : ∀ i, (D i).toLinearMap.IsSymmetric)
    (v : Fin m → ↥(⋀[ℝ]^k V)) :
    0 ≤ ∑ i, ∑ j, ⟪fderiv ℝ (wedge k) A (D i * Ring.inverse A * D j) (v j),v i⟫ := by
  let F := fun (t : ℝ) => ∑ i, ∑ j, ⟪wedge k (A+t • (D i * Ring.inverse A * D j)) (v j),v i⟫
  have hd : HasDerivAt F (∑ i, ∑ j, ⟪fderiv ℝ (wedge k) A (D i * Ring.inverse A * D j)
      (v j),v i⟫) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    have h := deriv_line ((wedge_smooth k).differentiable (by norm_num)) A (D i * Ring.inverse A * D j)
    simpa using (h.clm_apply (hasDerivAt_const _ (v j))).inner ℝ (hasDerivAt_const _ (v i))
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [slope_def_field,sub_zero]
  refine div_nonneg (sub_nonneg.mpr ?_) ht'.le
  simpa only [F,zero_smul,add_zero] using gram_bound ha hp D hs v ht'.le

end Dar.Prekopa
