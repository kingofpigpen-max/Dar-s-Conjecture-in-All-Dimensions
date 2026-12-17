module

public import Dar.MeanOrder
public import Dar.MeanDiagonal

@[expose] public section

/-!
# Normalization and rescaling of the geometric mean

For a pair of positive forms, the variational integral agrees with
the power on the range of the first form whenever its kernel is
contained in the kernel of the second. Separate homogeneity, in
contrast, requires no condition on either kernel.
-/

open LinearMap Set
open scoped RealInnerProductSpace

namespace Dar.GeometricMean
open PowerGap

variable {p s t : ℝ}

section
variable {V : Type*} [AddCommGroup V] {f g : V → ℝ}

theorem homogeneous (p : ℝ) (hs : 0 ≤ s) (f g : V → ℝ) (x : V) :
    mean p (fun y => s*f y) (fun y => s*g y) x = s * mean p f g x := by
  rw [mean,mean,← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall (fun t => ?_)
  simp only [kernel,parallel]
  rw [mul_left_comm s,Real.mul_iInf_of_nonneg hs]
  apply congrArg (t^p / t * ·)
  apply iInf_congr
  intro y
  ring

theorem mean_zero_left (p : ℝ) (hf : Positive f) (hg : Positive g)
    {x : V} (hx : f x = 0) : mean p f g x = 0 := by
  apply MeasureTheory.integral_eq_zero_of_ae
  filter_upwards [weight_pos p] with t ht
  have hle := parallel_le hf.nonneg hg.nonneg ht x 0
  rw [sub_zero,hx,hg.zero,mul_zero,add_zero] at hle
  rw [kernel,le_antisymm hle (parallel_nonneg hf.nonneg hg.nonneg ht x),mul_zero]
  rfl

end

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {A B : V →ₗ[ℝ] V}

theorem rescale (hA : A.IsPositive) (hB : B.IsPositive) (hp : p ∈ Ioo 0 1)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (x : V) :
    mean p (fun y => s*⟪A y,y⟫) (fun y => t*⟪B y,y⟫) x =
      s^(1-p)*t^p * mean p (fun y => ⟪A y,y⟫) (fun y => ⟪B y,y⟫) x := by
  obtain ⟨n,T,a,b,hT,ha,hb,hf,hg⟩ := simultaneous hA hB
  have hf' (x) : s*⟪A x,x⟫ = ∑ i, (T x i)^2*(s*a i) := by
    rw [hf,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hg' (x) : t*⟪B x,x⟫ = ∑ i, (T x i)^2*(t*b i) := by
    rw [hg,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [diagonal_euclidean hp T hT (fun i => mul_nonneg hs (ha i))
    (fun i => mul_nonneg ht (hb i)) hf' hg',diagonal_euclidean hp T hT ha hb hf hg,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.mul_rpow hs (ha i),Real.mul_rpow ht (hb i)]
  ring

theorem mean_relative (hA : A.IsPositive) (hB : B.IsPositive)
    (hp : p ∈ Ioo 0 1) (hk : ∀ x, ⟪A x,x⟫ = 0 → ⟪B x,x⟫ = 0) (x : V) :
    mean p (fun y => ⟪A y,y⟫) (fun y => ⟪B y,y⟫) x = relative hA hB p x := by
  obtain ⟨n,T,b,hT,hb,hf,hg,hr⟩ := relative_coordinates hA hB hk
  have hf' (x) : ⟪A x,x⟫ = ∑ i, (T x i)^2*1 := by simpa using hf x
  rw [diagonal_euclidean hp T hT (fun _ => zero_le_one) hb hf' hg,hr]
  simp

end Dar.GeometricMean
