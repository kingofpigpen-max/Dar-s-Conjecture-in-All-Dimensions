module

public import Dar.WedgeOrder
public import Dar.WedgeScalar
public import Dar.Perturbed

@[expose] public section

/-!
# Quadratic costs of displacements on two faces

We construct an attainable cost on the common tangent space. A single
calculation gives both the convex combination estimate on one face and
the geometric mean estimate on the sum of two faces. The construction
works also for singular shape operators.
-/

open LinearMap Set exteriorPower
open scoped RealInnerProductSpace

namespace Dar.Wedge

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {k : ℕ}
  {ι : Type*} [Fintype ι] [LinearOrder ι]
  {A B : V →ₗ[ℝ] V}


variable {s t : ℝ}

omit [LinearOrder ι] [FiniteDimensional ℝ V] in
private theorem attain (hs : 0 < s) (ht : 0 < t)
    {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {T : V →ₗ[ℝ] EuclideanSpace ℝ ι} (hT : Function.Surjective T)
    (hA : ∀ x, ⟪A x,x⟫ = ∑ i, (T x i)^2 * a i)
    (hB : ∀ x, ⟪B x,x⟫ = ∑ i, (T x i)^2 * b i) (z : V) :
    ∃ x y, s • x + t • y = z ∧
      s*⟪A x,x⟫ + t*⟪B y,y⟫ = ∑ i, (T z i)^2 * cost s t (a i) (b i) := by
  choose u v huv hcost using fun i => cost_attained hs ht (ha i) (hb i) (T z i)
  obtain ⟨x,hx⟩ := hT (WithLp.toLp 2 u)
  let y := t⁻¹ • (z - s • x)
  have he : s • x + t • y = z := by
    unfold y
    rw [smul_smul,
      mul_inv_cancel₀ ht.ne',one_smul,add_sub_cancel]
  have hy (i) : T y i = v i := by
    have h := congrArg (fun w => T w i) he
    simp [map_add,map_smul,hx] at h
    exact mul_left_cancel₀ ht.ne' (add_left_cancel (h.trans (huv i).symm))
  refine ⟨x,y,he,?_⟩
  rw [hA,hB,hx,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [hy]; exact hcost i

noncomputable def value (k : ℕ) (A : V →ₗ[ℝ] V) (x : ⋀[ℝ]^k V) : ℝ :=
  ⟪exteriorPower.map k A x,x⟫

def Attained (s t : ℝ) (A B M : V →ₗ[ℝ] V) : Prop :=
  ∀ z, ∃ x y, s • x + t • y = z ∧ s*⟪A x,x⟫ + t*⟪B y,y⟫ = ⟪M z,z⟫

theorem binary (hs : 0 < s) (ht : 0 < t) (hA : A.IsPositive) (hB : B.IsPositive) :
    ∃ M : V →ₗ[ℝ] V, M.IsPositive ∧ Attained s t A B M ∧
    ∀ p ∈ Ioo (0 : ℝ) 1, ∀ k, ∀ x : ⋀[ℝ]^k V, value k M x ≤
      (((1-p)/s)^(1-p) * (p/t)^p)^k * GeometricMean.mean p (value k A) (value k B) x := by
  obtain ⟨n,T,a,b,hT,ha,hb,h₁,h₂⟩ := GeometricMean.simultaneous hA hB
  let m (i) := cost s t (a i) (b i)
  have hm (i) : 0 ≤ m i := cost_nonneg hs ht (ha i) (hb i)
  have hd : (diagonal m).IsPositive := by
    refine ⟨diagonal_symm m,fun x => ?_⟩
    change 0 ≤ ⟪diagonal m x,x⟫
    rw [diagonal_inner]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_self_nonneg _) (hm i)
  let M := adjoint T ∘ₗ (diagonal m ∘ₗ T)
  have hpM : M.IsPositive := hd.adjoint_conj T
  have hM (z : V) : ⟪M z,z⟫ = ∑ i, (T z i)^2 * m i := by
    unfold M
    rw [LinearMap.comp_apply,adjoint_inner_left,LinearMap.comp_apply,diagonal_inner]
    simp only [sq]
  refine ⟨M,hpM,?_,?_⟩
  · intro z
    rw [hM]
    exact attain hs ht ha hb hT h₁ h₂ z
  intro p hp k x
  have hf : ∀ y, value k A y = ∑ I, (coords k T y I)^2 * entry a I :=
    expression hA.isSymmetric h₁
  have hg : ∀ y, value k B y = ∑ I, (coords k T y I)^2 * entry b I :=
    expression hB.isSymmetric h₂
  rw [GeometricMean.diagonal_euclidean hp (coords k T) (coords_surj k hT)
    (entry_nonneg ha) (entry_nonneg hb) hf hg,Finset.mul_sum,value,expression hpM.isSymmetric hM]
  apply Finset.sum_le_sum
  intro I _
  have h := entry_cost_le hs ht ha hb (sub_pos.mpr hp.2) hp.1 (sub_add_cancel 1 p) I
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by ring)

end Dar.Wedge
