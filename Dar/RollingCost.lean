module

public import Dar.RollingTaylor

@[expose] public section

/-!
# Quadratic costs for tangential perturbations

The velocity is projected onto the common tangent plane. This allows
the minimization of the quadratic costs to be performed in the ambient
space, even when the shape operators are singular.
-/

open Set ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace Dar.Boundary
open Competitor

variable {n : ℕ} {K L Y : ConvexBody (E n)} {u : U n} {x y : E n} {s t σ : ℝ}
  {A B M : E n →ₗ[ℝ] E n}

/-- A quadratic upper bound on the required inward normal displacement. -/
def ArcCost (K : ConvexBody (E n)) (u : U n) (x : E n) (M : E n →ₗ[ℝ] E n) : Prop :=
  ∀ v : E n, ∀ δ : ℝ, 0 < δ → ∀ᶠ τ in 𝓝 (0 : ℝ),
    testArc x (v - ⟪u.val,v⟫ • u.val) u (⟪M v,v⟫ + δ) τ ∈ K

private theorem projected_tangent (u : U n) (v : E n) :
    ⟪u.val,v - ⟪u.val,v⟫ • u.val⟫ = 0 := by
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp u.property,one_pow,mul_one,sub_self]

theorem shape_projected (hs : 0 < s) (hx : (u,x) ∈ bundle (Y+s • unitBall n))
    (hd : DifferentiableAt ℝ (gauss Y) x) (v : E n) :
    ⟪shape Y x (v - ⟪u.val,v⟫ • u.val),v - ⟪u.val,v⟫ • u.val⟫ = ⟪shape Y x v,v⟫ := by
  have h₀ : 0 < coreDist Y x := by rw [coreDist_eq hs.le hx]; exact hs
  rw [←gauss_eq hs hx,map_sub,map_smul,shape_normal h₀ hd,smul_zero,sub_zero,
    inner_sub_right,real_inner_smul_right,shape_tangent h₀ hd,mul_zero,sub_zero]

theorem arcCost_shape (hs : 0 < s) (hx : (u,x) ∈ bundle (Y+s • unitBall n))
    (hd : DifferentiableAt ℝ (gauss Y) x) :
    ArcCost (Y+s • unitBall n) u x (shape Y x).toLinearMap := by
  intro v δ hδ
  have h := testArc_mem hs hx hd (projected_tangent u v) hδ
  rw [shape_projected hs hx hd] at h
  exact h

theorem ArcCost.shape_le (h : ArcCost (Y+s • unitBall n) u x M)
    (hs : 0 < s) (hx : (u,x) ∈ bundle (Y+s • unitBall n))
    (hd : DifferentiableAt ℝ (gauss Y) x) (v : E n) :
    ⟪shape Y x v,v⟫ ≤ ⟪M v,v⟫ := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  have he := shape_le_of_testArc hs hx hd (projected_tangent u v) (h v δ hδ)
  rw [shape_projected hs hx hd] at he
  exact he

theorem ArcCost.mono (h : ArcCost K u x M) (hi : K ≤ L) : ArcCost L u x M :=
  fun v δ hδ => (h v δ hδ).mono fun _ hτ => hi hτ

theorem ArcCost.binary (hA : ArcCost K u x A) (hB : ArcCost L u y B)
    (hs : 0 < s) (ht : 0 < t)
    (hM : ∀ z, ∃ v w, s • v + t • w = z ∧ s*⟪A v,v⟫ + t*⟪B w,w⟫ = ⟪M z,z⟫) :
    ArcCost (s • K + t • L) u (s • x + t • y) M := by
  intro z δ hδ
  obtain ⟨v,w,rfl,hc⟩ := hM z
  let ε := δ / (s+t)
  have hε : 0 < ε := div_pos hδ (add_pos hs ht)
  have he : ⟪M (s • v + t • w),s • v + t • w⟫ + δ =
      s * (⟪A v,v⟫ + ε) + t * (⟪B w,w⟫ + ε) := by
    have hp : ε * (s+t) = δ := div_mul_cancel₀ δ (add_pos hs ht).ne'
    rw [←hc,←hp]
    ring
  filter_upwards [hA v ε hε,hB w ε hε] with τ hv hw
  change _ ∈ (↑(s • K + t • L) : Set (E n))
  rw [coe_add,coe_smul,coe_smul]
  refine ⟨_,⟨_,hv,rfl⟩,_,⟨_,hw,rfl⟩,?_⟩
  rw [he,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  unfold testArc
  module

theorem ArcCost.binary_same (hA : ArcCost K u x A) (hB : ArcCost K u y B)
    (hs : 0 < s) (ht : 0 < t) (hst : s+t = 1)
    (hM : ∀ z, ∃ v w, s • v + t • w = z ∧ s*⟪A v,v⟫ + t*⟪B w,w⟫ = ⟪M z,z⟫) :
    ArcCost K u (s • x + t • y) M := by
  apply (hA.binary hB hs ht hM).mono
  intro z hz
  change z ∈ (↑(s • K + t • K) : Set (E n)) at hz
  rw [coe_add,coe_smul,coe_smul] at hz
  obtain ⟨_,⟨v,hv,rfl⟩,_,⟨w,hw,rfl⟩,rfl⟩ := hz
  exact K.convex hv hw hs.le ht.le hst

theorem ArcCost.shift (h : ArcCost K u x M) (_hσ : 0 ≤ σ) :
    ArcCost (K+σ • unitBall n) u (x+σ • u.val) M := by
  intro v δ hδ
  filter_upwards [h v δ hδ] with τ hm
  change _ ∈ (↑(K+σ • unitBall n) : Set (E n))
  rw [coe_add,coe_smul,coe_unitBall]
  refine ⟨_,hm,_,⟨u.val,?_,rfl⟩,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right,mem_sphere_zero_iff_norm.mp u.property]
  · unfold testArc
    abel_nf

theorem ArcCost.add (hA : ArcCost K u x A) (hB : ArcCost L u y B)
    (hM : ∀ z, ∃ v w, v + w = z ∧ ⟪A v,v⟫ + ⟪B w,w⟫ = ⟪M z,z⟫) :
    ArcCost (K+L) u (x+y) M := by
  have h := hA.binary hB (s := 1) (t := 1) (M := M) zero_lt_one zero_lt_one
    (by simpa only [one_smul,one_mul] using hM)
  simpa only [one_smul] using h

end Dar.Boundary
