module

public import Dar.WedgeDiagonal

@[expose] public section

/-!
# Order of exterior powers

Simultaneous coordinates for two forms preserve their order entry by
entry. The same is true after taking products of k entries.
-/

open LinearMap Set exteriorPower
open scoped RealInnerProductSpace

namespace Dar.Wedge

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {k : ℕ}
  {ι : Type*} [Fintype ι] [LinearOrder ι]
  {A B : V →ₗ[ℝ] V}


theorem symmetric (hA : A.IsSymmetric) (k : ℕ) :
    (exteriorPower.map k A).IsSymmetric := by
  intro x y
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
      simp only [map_apply_ιMulti,inner_ιMulti_ιMulti,Function.comp_apply,hA _ _]

theorem positive (hA : A.IsPositive) (k : ℕ) : (exteriorPower.map k A).IsPositive := by
  obtain ⟨_,T,a,b,_,ha,_,h,_⟩ := GeometricMean.simultaneous hA hA
  refine ⟨symmetric hA.isSymmetric k,?_⟩
  intro x
  change 0 ≤ ⟪exteriorPower.map k A x,x⟫
  rw [expression hA.isSymmetric h]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (entry_nonneg ha _)

theorem mono (hA : A.IsPositive) (hB : B.IsPositive)
    (h : ∀ x, ⟪A x,x⟫ ≤ ⟪B x,x⟫) (x : ⋀[ℝ]^k V) :
    ⟪exteriorPower.map k A x,x⟫ ≤ ⟪exteriorPower.map k B x,x⟫ := by
  obtain ⟨n,T,a,b,hT,ha,_,h₁,h₂⟩ := GeometricMean.simultaneous hA hB
  have hab (i) : a i ≤ b i := by
    obtain ⟨y,hy⟩ := hT (EuclideanSpace.single i 1)
    have h' := h y
    rw [h₁,h₂,hy,Finset.sum_eq_single i,Finset.sum_eq_single i] at h'
    · simpa using h'
    all_goals first | (intro j _ hj; simp [hj]) | simp
  rw [expression hA.isSymmetric h₁,expression hB.isSymmetric h₂]
  exact Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => ha _) (fun _ _ => hab _)) (sq_nonneg _)

end Dar.Wedge
