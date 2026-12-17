module

public import Dar.RollingNormal

@[expose] public section

/-!
# The distance and the normalized Gauss map

The distance from the core Y is the defining function of every outer
parallel body. Its unit gradient is constant along each open normal ray.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal
namespace Dar.Boundary
open Competitor

variable {n : ℕ} {Y : ConvexBody (E n)} {x y : E n} {u : U n} {s t : ℝ}

/-- Distance from the core of a parallel body. -/
noncomputable def coreDist (Y : ConvexBody (E n)) (x : E n) : ℝ := ‖x - nearest Y x‖

/-- Unit normal of the outer parallel body through x, extended by zero on Y. -/
noncomputable def gauss (Y : ConvexBody (E n)) (x : E n) : E n :=
  NormedSpace.normalize (x - nearest Y x)

/-- Ambient derivative of the Gauss map. -/
noncomputable def shape (Y : ConvexBody (E n)) (x : E n) := fderiv ℝ (gauss Y) x

theorem nearest_eq_of_support (hy : y ∈ Y) (h : ∀ z ∈ Y, ⟪x-y,z-y⟫ ≤ 0) :
    nearest Y x = y := by
  have h₁ := nearest_support Y x y hy
  have h₂ := h _ (nearest_mem Y x)
  rw [←neg_sub (nearest Y x) y,inner_neg_right] at h₁
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  rw [←real_inner_self_eq_norm_sq,inner_sub_left]
  rw [inner_sub_left] at h₁ h₂
  linarith only [h₁,h₂]

theorem nearest_ray (hx : (u,x) ∈ bundle Y) (hs : 0 ≤ s) :
    nearest Y (x+s • u.val) = x :=
  add_right_cancel (parallel_point hs (parallel_bundle hs hx)).1.symm

theorem coreDist_ray (hx : (u,x) ∈ bundle Y) (hs : 0 ≤ s) :
    coreDist Y (x+s • u.val) = s := by
  rw [coreDist,nearest_ray hx hs,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs,
    mem_sphere_zero_iff_norm.mp u.property,mul_one]

theorem gauss_ray (hx : (u,x) ∈ bundle Y) (hs : 0 < s) :
    gauss Y (x+s • u.val) = u.val := by
  rw [gauss,nearest_ray hx hs.le,add_sub_cancel_left,NormedSpace.normalize_smul_of_pos hs,
    NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp u.property)]

theorem coreDist_eq (hs : 0 ≤ s) (hx : (u,x) ∈ bundle (Y + s • unitBall n)) :
    coreDist Y x = s := by
  obtain ⟨he,hb⟩ := parallel_point hs hx
  rw [he,coreDist_ray hb hs]

theorem gauss_eq (hs : 0 < s) (hx : (u,x) ∈ bundle (Y + s • unitBall n)) :
    gauss Y x = u.val := by
  obtain ⟨he,hb⟩ := parallel_point hs.le hx
  rw [he,gauss_ray hb hs]

theorem coreDist_continuous (Y : ConvexBody (E n)) : Continuous (coreDist Y) :=
  (residual_lipschitz Y).continuous.norm

theorem gauss_continuousAt (hx : 0 < coreDist Y x) : ContinuousAt (gauss Y) x :=
  ((coreDist_continuous Y).continuousAt.inv₀ hx.ne').smul (residual_lipschitz Y).continuous.continuousAt

theorem norm_gauss (hx : 0 < coreDist Y x) : ‖gauss Y x‖ = 1 :=
  NormedSpace.norm_normalize_eq_one_iff.mpr (norm_pos_iff.mp hx)

theorem gauss_decomp (Y : ConvexBody (E n)) (x : E n) :
    nearest Y x + coreDist Y x • gauss Y x = x := by
  rw [coreDist,gauss,NormedSpace.norm_smul_normalize,add_sub_cancel]

theorem gauss_bundle (hx : 0 < coreDist Y x) :
    (⟨gauss Y x,mem_sphere_zero_iff_norm.mpr (norm_gauss hx)⟩,nearest Y x) ∈ bundle Y := by
  refine ⟨nearest_mem Y x,le_antisymm (Y.inner_le_innerSupportFun _ (nearest_mem Y x))
    (innerSupportFun_le_iff.mpr ?_)⟩
  intro z hz
  change ⟪z,gauss Y x⟫ ≤ ⟪nearest Y x,gauss Y x⟫
  rw [←sub_nonpos,←inner_sub_left,real_inner_comm]
  change ⟪(coreDist Y x)⁻¹ • (x-nearest Y x),z-nearest Y x⟫ ≤ 0
  rw [real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hx.le) (nearest_support Y x z hz)

theorem mem_parallel_iff (hs : 0 ≤ s) :
    x ∈ Y + s • unitBall n ↔ coreDist Y x ≤ s := by
  change x ∈ (↑(Y + s • unitBall n) : Set (E n)) ↔ _
  rw [coe_add,coe_smul,coe_unitBall]
  constructor
  · rintro ⟨y,hy,_,⟨v,hv,rfl⟩,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right] at hv
    rw [coreDist,nearest_dist]
    have hb : BddBelow (range (fun z : Y => ‖y+s • v - z.val‖)) := by
      refine ⟨0,?_⟩
      rintro _ ⟨z,rfl⟩
      exact norm_nonneg _
    refine (ciInf_le hb (⟨y,hy⟩ : Y)).trans ?_
    change ‖y+s • v - y‖ ≤ _
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs]
    exact mul_le_of_le_one_right hs hv
  · intro h
    refine ⟨nearest Y x,nearest_mem Y x,x-nearest Y x,?_,by abel⟩
    rcases hs.eq_or_lt with rfl|hs
    · have he := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
      exact ⟨0,Metric.mem_closedBall_self zero_le_one,(zero_smul _ _).trans he.symm⟩
    · refine ⟨s⁻¹ • (x-nearest Y x),?_,smul_inv_smul₀ hs.ne' _⟩
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hs).le,
        inv_mul_le_iff₀ hs,mul_one]
      exact h

end Dar.Boundary
