module

public import Dar.WedgeDisplacement
public import Dar.MeanOrder

@[expose] public section

/-!
# Mixtures and sums of quadratic costs

A convex combination has a representative whose exterior powers are
bounded by the arithmetic means. For the sum, the estimate involves
the weighted geometric mean and the sharp degree-dependent constant.
-/

open LinearMap Set exteriorPower
open scoped RealInnerProductSpace

namespace Dar.Wedge

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {k : ℕ}
  {ι : Type*} [Fintype ι] [LinearOrder ι]
  {A B : V →ₗ[ℝ] V}


theorem arithmetic {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s+t=1)
    (hA : A.IsPositive) (hB : B.IsPositive) (x : V) :
    GeometricMean.mean t (fun v => ⟪A v,v⟫) (fun v => ⟪B v,v⟫) x ≤
      s*⟪A x,x⟫ + t*⟪B x,x⟫ := by
  obtain ⟨n,T,a,b,hT,ha,hb,h₁,h₂⟩ := GeometricMean.simultaneous hA hB
  rw [GeometricMean.diagonal_euclidean ⟨ht,by linarith⟩ T hT ha hb h₁ h₂,
    h₁,h₂,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [show 1-t=s by linarith,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (Real.geom_mean_le_arith_mean2_weighted
    hs.le ht.le (ha i) (hb i) hst) (sq_nonneg _)).trans_eq (by ring)

theorem mixture {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s+t=1)
    (hA : A.IsPositive) (hB : B.IsPositive) :
    ∃ M : V →ₗ[ℝ] V, M.IsPositive ∧ Attained s t A B M ∧
    ∀ k, ∀ x : ⋀[ℝ]^k V, value k M x ≤ s*value k A x+t*value k B x := by
  obtain ⟨M,hm,hatt,h⟩ := binary hs ht hA hB
  refine ⟨M,hm,hatt,?_⟩
  intro k x
  have he := h t ⟨ht,by linarith⟩ k x
  rw [show 1-t=s by linarith,div_self hs.ne',div_self ht.ne',
    Real.one_rpow,Real.one_rpow,one_mul,one_pow,one_mul] at he
  exact he.trans (arithmetic hs ht hst (positive hA k) (positive hB k) x)

theorem sum (hA : A.IsPositive) (hB : B.IsPositive) :
    ∃ M : V →ₗ[ℝ] V, M.IsPositive ∧ Attained 1 1 A B M ∧
    ∀ w ∈ Ioo (0 : ℝ) 1, ∀ k, ∀ x : ⋀[ℝ]^k V, value k M x ≤
      (Perturbed.c w)^k * GeometricMean.mean (1-w) (value k A) (value k B) x := by
  obtain ⟨M,hm,hatt,h⟩ := binary one_pos one_pos hA hB
  have bound (w : ℝ) (hw : w ∈ Ioo (0 : ℝ) 1) (k : ℕ) (x : ⋀[ℝ]^k V) :
      value k M x ≤
        (Perturbed.c w)^k * GeometricMean.mean (1-w) (value k A) (value k B) x := by
    have hp : 1-w ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hw.2,sub_lt_self 1 hw.1⟩
    simpa only [sub_sub_cancel,div_one,Perturbed.c] using h (1-w) hp k x
  exact ⟨M,hm,hatt,bound⟩

end Dar.Wedge
