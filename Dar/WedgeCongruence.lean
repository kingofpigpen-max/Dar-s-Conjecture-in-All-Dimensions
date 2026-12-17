module

public import Dar.MeanDiagonal
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower

@[expose] public section

/-!
# Exterior powers of quadratic forms

The determinant formula for the scalar product on decomposable
vectors gives congruence by any linear map. Surjective maps allow
the common kernel of a pair of forms to be discarded.
-/

open LinearMap Set exteriorPower
open scoped RealInnerProductSpace

namespace Dar.Wedge

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {k : ℕ}
  {ι : Type*} [Fintype ι] [LinearOrder ι]
  {A B : V →ₗ[ℝ] V}


theorem congruence (T : V →ₗ[ℝ] W) (D : W →ₗ[ℝ] W)
    (h : ∀ x y, ⟪A x,y⟫ = ⟪D (T x),T y⟫) (x y : ⋀[ℝ]^k V) :
    ⟪exteriorPower.map k A x,y⟫ =
      ⟪exteriorPower.map k D (exteriorPower.map k T x),exteriorPower.map k T y⟫ := by
  have hx : x ∈ Submodule.span ℝ (Set.range (ιMulti ℝ k (M := V))) := by simp [ιMulti_span]
  have hy : y ∈ Submodule.span ℝ (Set.range (ιMulti ℝ k (M := V))) := by simp [ιMulti_span]
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x z _ _ a b => simp only [map_add,inner_add_left,a,b]
  | smul c x _ a => simp only [map_smul,real_inner_smul_left,a]
  | mem x hx =>
    obtain ⟨u,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => simp
    | add y z _ _ a b => simp only [map_add,inner_add_right,a,b]
    | smul c y _ a => simp only [map_smul,real_inner_smul_right,a]
    | mem y hy =>
      obtain ⟨v,rfl⟩ := hy
      simp only [map_apply_ιMulti,inner_ιMulti_ιMulti,Function.comp_apply,h]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem polarized (T : V →ₗ[ℝ] W) (D : W →ₗ[ℝ] W) (hA : A.IsSymmetric)
    (hD : D.IsSymmetric) (h : ∀ x, ⟪A x,x⟫ = ⟪D (T x),T x⟫) (x y : V) :
    ⟪A x,y⟫ = ⟪D (T x),T y⟫ := by
  have hxy := h (x+y)
  simp only [map_add,inner_add_left,inner_add_right,h,hA y x,hD (T y) (T x),
    real_inner_comm (A x) y,real_inner_comm (D (T x)) (T y)] at hxy
  linarith

noncomputable def diagonal (a : ι → ℝ) :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun x := WithLp.toLp 2 fun i => a i * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]

omit [LinearOrder ι] in
theorem diagonal_inner (a : ι → ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪diagonal a x,y⟫ = ∑ i, (x i * y i)*a i := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪a i * x i,y i⟫ = _
  rw [Real.inner_apply]
  ring

omit [LinearOrder ι] in
theorem diagonal_symm (a : ι → ℝ) : (diagonal a).IsSymmetric := by
  intro x y
  rw [real_inner_comm (diagonal a y),diagonal_inner,diagonal_inner]
  simp only [mul_comm (x _) (y _)]

theorem diagonal_basis (a : ι → ℝ) (i : ι) :
    diagonal a (EuclideanSpace.basisFun ι ℝ i) = a i • EuclideanSpace.basisFun ι ℝ i := by
  ext j
  by_cases h : j = i
  · subst j; simp [diagonal]
  · simp [diagonal,h]

end Dar.Wedge
