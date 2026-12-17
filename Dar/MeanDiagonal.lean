module

public import Dar.GeometricMean

@[expose] public section

/-!
# Simultaneous diagonalization of positive semidefinite forms

The sum of the forms induces the Euclidean metric on the quotient
by their common kernel. In that metric the two operators add to the
identity, so either eigenbasis diagonalizes both.
-/

open LinearMap Set
open scoped RealInnerProductSpace

namespace Dar.GeometricMean
open PowerGap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι : Type*} [Fintype ι] {a b : ι → ℝ} {p : ℝ} {f g : V → ℝ}

theorem diagonal_euclidean (hp : p ∈ Ioo 0 1) (T : V →ₗ[ℝ] EuclideanSpace ℝ ι)
    (hT : Function.Surjective T) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hf : ∀ x, f x = ∑ i, (T x i)^2*a i) (hg : ∀ x, g x = ∑ i, (T x i)^2*b i) (x : V) :
    mean p f g x = ∑ i, (T x i)^2*(a i)^(1-p)*(b i)^p :=
  diagonal hp (fun z i => T z i)
    (fun y => by obtain ⟨z,hz⟩ := hT (WithLp.toLp 2 y); exact ⟨z,by simp [hz]⟩)
    (fun x y => by ext i; simp) ha hb hf hg x

variable [FiniteDimensional ℝ V] {X A B : V →ₗ[ℝ] V}

/-- Diagonalization relative to X for a second form whose kernel
contains the kernel of X. -/
theorem relative_coordinates (hX : X.IsPositive) (hA : A.IsPositive)
    (hk : ∀ x, ⟪X x,x⟫ = 0 → ⟪A x,x⟫ = 0) :
    ∃ (n : ℕ) (T : V →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ),
      Function.Surjective T ∧ (∀ i, 0 ≤ a i) ∧
      (∀ x, ⟪X x,x⟫ = ∑ i, (T x i)^2) ∧
      (∀ x, ⟪A x,x⟫ = ∑ i, (T x i)^2*a i) ∧
      (∀ p x, relative hX hA p x = ∑ i, (T x i)^2*(a i)^p) := by
  let hD := hA.adjoint_conj (lift hX)
  let e := basis hD
  let T := e.repr.toLinearEquiv.toLinearMap ∘ₗ project hX
  have he (x) (i) : T x i = ⟪project hX x,e i⟫ := by
    change e.repr (project hX x) i = _
    rw [e.repr_apply_apply,real_inner_comm]
  refine ⟨_,T,eig hD,?_,eig_nonneg hD,?_,?_,?_⟩
  · intro y
    exact ⟨lift hX (e.repr.symm y),by
      change e.repr (project hX (lift hX (e.repr.symm y))) = y
      rw [project_lift,e.repr.apply_symm_apply]⟩
  · intro x
    simp_rw [he,e.sum_sq_inner_left,project_norm]
  · intro x
    simp_rw [he]
    change ⟪A x,x⟫ = eval hD id (project hX x)
    rw [eval_id,LinearMap.comp_apply,LinearMap.comp_apply,adjoint_inner_left]
    exact (descend hX hA hk (project_lift hX _)).symm
  · intro p x
    simp_rw [he]
    rfl

theorem simultaneous (hA : A.IsPositive) (hB : B.IsPositive) :
    ∃ (n : ℕ) (T : V →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (a b : Fin n → ℝ),
      Function.Surjective T ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ b i) ∧
      (∀ x, ⟪A x,x⟫ = ∑ i, (T x i)^2*a i) ∧
      (∀ x, ⟪B x,x⟫ = ∑ i, (T x i)^2*b i) := by
  have hk (x) (hx : ⟪(A+B) x,x⟫ = 0) : ⟪B x,x⟫ = 0 := by
    rw [LinearMap.add_apply,inner_add_left] at hx
    linarith only [hx,hA.inner_nonneg_left x,hB.inner_nonneg_left x]
  obtain ⟨n,T,b,hT,hb,hs,hB',_⟩ := relative_coordinates (hA.add hB) hB hk
  have hA' (x) : ⟪A x,x⟫ = ∑ i, (T x i)^2*(1-b i) := by
    simp_rw [mul_sub,mul_one,Finset.sum_sub_distrib,← hs,← hB',LinearMap.add_apply,
      inner_add_left,add_sub_cancel_right]
  refine ⟨n,T,fun i => 1-b i,b,hT,?_,hb,hA',hB'⟩
  intro i
  obtain ⟨x,hx⟩ := hT (EuclideanSpace.single i 1)
  have h := hA.inner_nonneg_left x
  rw [hA',hx,Finset.sum_eq_single i] at h
  · simpa using h
  · intro j _ hj
    simp [hj]
  · simp

end Dar.GeometricMean
