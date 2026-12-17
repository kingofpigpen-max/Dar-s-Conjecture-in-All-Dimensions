module

public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.NumberOperator

@[expose] public section

/-!
# Curvature and the derivative of the form energy

We use the Gram pairing on continuous alternating forms. The symmetry
of the metric variation kills one term of the curvature contraction.
The other is the degree operator, so there is no need to choose a
frame diagonalizing the variation.
-/

open TauCeti Module
open scoped RealInnerProductSpace

namespace Dar.Forms

noncomputable section

abbrev Form (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) :=
  V [⋀^Fin k]→L[ℝ] ℝ

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {k : ℕ}

/-- Exterior multiplication by the covector dual to v. -/
def exterior (v : V) : Form V k →ₗ[ℝ] Form V (k+1) :=
  (alternatingFormEquiv V (k+1)).toLinearMap.comp
    ((ExteriorAlgebra.wedgeLeft v k).comp (alternatingFormEquiv V k).symm.toLinearMap)

theorem exterior_equiv (v : V) (x : ⋀[ℝ]^k V) :
    exterior v (alternatingFormEquiv V k x) =
      alternatingFormEquiv V (k+1) (ExteriorAlgebra.wedgeLeft v k x) := by
  simp [exterior]

theorem exterior_apply (v : V) (α : Form V k) (w : Fin (k+1) → V) :
    exterior v α w =
      (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ v)).wedge
        α (w ∘ Fin.cast (Nat.add_comm 1 k)) := by
  obtain ⟨x,rfl⟩ := (alternatingFormEquiv V k).surjective α
  rw [exterior_equiv,alternatingFormEquiv_wedgeLeft_apply]

/-- Pointwise adjointness of exterior multiplication and contraction. -/
theorem exterior_adjoint (u : V) (α : Form V k) (β : Form V (k+1)) :
    alternatingFormInner V (k+1) (exterior u α) β =
      alternatingFormInner V k α (β.curryLeft u) := by
  obtain ⟨x,rfl⟩ := (alternatingFormEquiv V k).surjective α
  obtain ⟨y,rfl⟩ := (alternatingFormEquiv V (k+1)).surjective β
  rw [exterior_equiv,← alternatingFormEquiv_koszulDifferential,
    alternatingFormInner_alternatingFormEquiv,alternatingFormInner_alternatingFormEquiv,
    inner_wedgeLeft_eq_inner_koszulDifferential]

theorem exterior_anticomm (u v : V) (α : Form V k) :
    exterior u (exterior v α) = -exterior v (exterior u α) := by
  obtain ⟨x,rfl⟩ := (alternatingFormEquiv V k).surjective α
  simp only [exterior_equiv,← map_neg]
  apply congrArg (alternatingFormEquiv V (k+2))
  apply Subtype.ext
  simp only [ExteriorAlgebra.coe_wedgeLeft_apply,Submodule.coe_neg,← mul_assoc]
  have h : ExteriorAlgebra.ι ℝ u * ExteriorAlgebra.ι ℝ v +
      ExteriorAlgebra.ι ℝ v * ExteriorAlgebra.ι ℝ u = 0 := by simp
  rw [eq_neg_of_add_eq_zero_left h,neg_mul,mul_neg]

theorem contract_exterior (u v : V) (α : Form V (k+1)) :
    (exterior v α).curryLeft u =
      ⟪u,v⟫ • α - exterior v (α.curryLeft u) := by
  obtain ⟨x,rfl⟩ := (alternatingFormEquiv V (k+1)).surjective α
  have he := LinearMap.congr_fun (wedgeLeft_comp_koszulDifferential_add (innerₗ V u) v k) x
  simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.id_apply,
    innerₗ_apply_apply] at he
  rw [exterior_equiv,← alternatingFormEquiv_koszulDifferential,
    ← alternatingFormEquiv_koszulDifferential,exterior_equiv,← map_smul,← map_sub,
    ← he,add_sub_cancel_left]

/-- The polarized form of the tensor B in the energy variation. -/
theorem exterior_inner (u v : V) (α β : Form V (k+1)) :
    alternatingFormInner V (k+2) (exterior u α) (exterior v β) =
      ⟪u,v⟫ * alternatingFormInner V (k+1) α β -
        alternatingFormInner V k (α.curryLeft v) (β.curryLeft u) := by
  rw [exterior_adjoint,contract_exterior,map_sub,map_smul,smul_eq_mul,
    alternatingFormInner_comm α (exterior _ _),exterior_adjoint,alternatingFormInner_comm
      (β.curryLeft u)]

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)

/-- The degree operator on covariant forms. -/
theorem degree_operator (α : Form V (k+1)) :
    ∑ j, exterior (b j) (α.curryLeft (b j)) = (k+1 : ℝ) • α := by
  obtain ⟨x,rfl⟩ := (alternatingFormEquiv V (k+1)).surjective α
  have he := LinearMap.congr_fun (b.toBasis.sum_wedgeLeft_comp_koszulDifferential_coord k) x
  simp only [LinearMap.sum_apply,LinearMap.comp_apply,b.coe_toBasis,b.toBasis_coord_real,
    ← Nat.cast_smul_eq_nsmul ℝ,LinearMap.smul_apply,LinearMap.id_apply,Nat.cast_add,
    Nat.cast_one] at he
  simp only [← alternatingFormEquiv_koszulDifferential,exterior_equiv,← map_sum,he,map_smul]

private theorem exterior_expand (v : V) (α : Form V k) :
    exterior v α = ∑ j, ⟪b j,v⟫ • exterior (b j) α := by
  obtain ⟨x,rfl⟩ := (alternatingFormEquiv V k).surjective α
  simp only [exterior_equiv,← map_smul,← map_sum]
  apply congrArg (alternatingFormEquiv V (k+1))
  apply Subtype.ext
  simp only [ExteriorAlgebra.coe_wedgeLeft_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower]
  nth_rw 1 [← b.sum_repr' v]
  simp only [map_sum,map_smul,Finset.sum_mul,smul_mul_assoc,mul_smul_comm]

variable (c : ι → V)

/-- The alternating part of a symmetric two-tensor vanishes. -/
theorem symmetric_exterior (hc : ∀ i j, ⟪b i,c j⟫ = ⟪b j,c i⟫) (α : Form V k) :
    ∑ j, exterior (b j) (exterior (c j) α) = 0 := by
  simp_rw [exterior_expand b (c _) α,map_sum,map_smul]
  suffices he : -(∑ i, ∑ j, ⟪b j,c i⟫ • exterior (b i) (exterior (b j) α)) =
      ∑ i, ∑ j, ⟪b j,c i⟫ • exterior (b i) (exterior (b j) α) by
    ext w
    exact eq_zero_of_neg_eq (DFunLike.congr_fun he w)
  conv_lhs => rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hc,exterior_anticomm (b i) (b j)]
  exact (smul_neg _ _).symm

/-- Curvature of the equiaffine connection acting on a positive-degree
form in an orthonormal frame. -/
def curvature (α : Form V (k+1)) (j i : ι) : Form V (k+1) :=
  exterior (c j) (α.curryLeft (b i)) - exterior (c i) (α.curryLeft (b j))

theorem curvature_contraction (hc : ∀ i j, ⟪b i,c j⟫ = ⟪b j,c i⟫)
    (α : Form V (k+1)) (i : ι) :
    ∑ j, exterior (b j) (curvature b c α j i) = (k+1 : ℝ) • exterior (c i) α := by
  simp only [curvature,map_sub,Finset.sum_sub_distrib,symmetric_exterior b c hc,zero_sub]
  simp_rw [exterior_anticomm (b _) (c i),Finset.sum_neg_distrib,neg_neg,← map_sum,
    degree_operator b α,map_smul]

/-- Derivative density of the energy under the metric variation c. -/
def variation (α : Form V k) : ℝ :=
  ∑ i, alternatingFormInner V (k+1) (exterior (b i) α) (exterior (c i) α)

theorem curvature_identity (hc : ∀ i j, ⟪b i,c j⟫ = ⟪b j,c i⟫)
    (α : Form V (k+1)) :
    ∑ i, ∑ j, alternatingFormInner V (k+2) (exterior (b i) α)
      (exterior (b j) (curvature b c α j i)) = (k+1 : ℝ) * variation b c α := by
  unfold variation
  simp only [← map_sum,curvature_contraction b c hc,map_smul,smul_eq_mul,Finset.mul_sum]

end

end Dar.Forms
