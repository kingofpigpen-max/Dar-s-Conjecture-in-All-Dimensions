module

public import Dar.IntersectionGap
public import Dar.RollingShape

@[expose] public section

/-!
# A two-point estimate for the transferred normal

The tangent ball of the second body controls the square of the
difference of its two normals. The argument does not require
differentiability of the Gauss map on the common boundary.
-/

open MeasureTheory Set ConvexBody Filter Topology Metric
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary.Intersection
open Competitor

variable {n : ℕ} {K L C Y : ConvexBody (E n)} {t r β : ℝ} {x y z o : E n} {u v : U n}

variable {u' v' : U n} {x' : E n} {b r' : ℝ}

theorem tangent_ball (ht : 0 < t) (he : L = Y+t • unitBall n)
    (hv : (v,x) ∈ bundle L) (hv' : (v',x') ∈ bundle L) :
    t * ‖v'.val-v.val‖^2 ≤ -2*⟪x'-x,v.val⟫ := by
  subst L
  obtain ⟨hx,hb⟩ := parallel_point ht.le hv
  obtain ⟨hx',hb'⟩ := parallel_point ht.le hv'
  have hle := Y.inner_le_innerSupportFun v.val hb'.1
  rw [← show ⟪nearest Y x,v.val⟫ = Y.innerSupportFun v.val from hb.2] at hle
  rw [hx,hx',norm_sub_sq_real,inner_sub_left,inner_add_left,inner_add_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp v.property,mem_sphere_zero_iff_norm.mp v'.property]
  linarith

theorem Match.normal_change (m : Match K L C o β u v x y b)
    (ht : 0 < t) (he : L = Y+t • unitBall n)
    (hu' : (u',x') ∈ bundle C) (hv' : (v',x') ∈ bundle L) :
    t*b * ‖v'.val-v.val‖^2 ≤ 2*⟪u'.val-u.val,x'-x⟫ := by
  have h₁ := mul_le_mul_of_nonneg_left (tangent_ball ht he m.boundary hv') m.pos.le
  have h₂ := m.compare _ hu'.1
  have h₃ : ⟪x'-x,u'.val⟫ ≥ 0 := by
    rw [inner_sub_left,show ⟪x',u'.val⟫ = C.innerSupportFun u'.val from hu'.2]
    exact sub_nonneg.mpr (C.inner_le_innerSupportFun _ m.first.1)
  rw [real_inner_comm,inner_sub_right]
  linarith

theorem normal_change_offset (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    ⟪u'.val-u.val,x'-x⟫ ≤
    ⟪u'.val-u.val,(x'+r' • u'.val)-(x+r • u.val)⟫ := by
  have h : ⟪u'.val,u.val⟫ ≤ 1 := by
    simpa only [mem_sphere_zero_iff_norm.mp u.property,mem_sphere_zero_iff_norm.mp u'.property,
      one_mul] using real_inner_le_norm u'.val u.val
  rw [show x'+r' • u'.val-(x+r • u.val) = (x'-x)+(r' • u'.val-r • u.val) by abel,
    inner_add_right]
  apply le_add_of_nonneg_right
  simp only [inner_sub_right,real_inner_smul_right,inner_sub_left,real_inner_self_eq_norm_sq,
    real_inner_comm u'.val u.val,
    mem_sphere_zero_iff_norm.mp u.property,mem_sphere_zero_iff_norm.mp u'.property]
  linarith [mul_le_mul_of_nonneg_left h hr,mul_le_mul_of_nonneg_left h hr']

noncomputable def transfer (C Y : ConvexBody (E n)) (t : ℝ) (z : E n) :=
  rollingNormal Y t (nearest C z)

theorem transfer_lip (C Y : ConvexBody (E n)) (t : ℝ) :
    ∃ M, LipschitzWith M (transfer C Y t) :=
  ⟨_,(rollingNormal_lipschitz Y t).comp (nearest_lipschitz C)⟩

theorem Match.transfer_eq (m : Match K L C o β u v x y b)
    (ht : 0 < t) (he : L = Y+t • unitBall n) (hr : 0 ≤ r) :
    transfer C Y t (x+r • u.val) = v.val := by
  rw [transfer,nearest_ray m.first hr]
  exact rollingNormal_eq ht (he ▸ m.boundary)

theorem Match.two_point {y' b'} (m : Match K L C o β u v x y b)
    (m' : Match K L C o β u' v' x' y' b') (ht : 0 < t) (he : L = Y+t • unitBall n)
    (hr : 0 < r) (hr' : 0 < r') :
    let a := x + r • u.val
    let a' := x' + r' • u'.val
    t*b * ‖transfer C Y t a' - transfer C Y t a‖^2 ≤
      2*⟪gauss C a' - gauss C a,a'-a⟫ := by
  dsimp only
  rw [m.transfer_eq ht he hr.le,m'.transfer_eq ht he hr'.le,gauss_ray m.first hr,
    gauss_ray m'.first hr']
  exact (m.normal_change ht he m'.first m'.boundary).trans
    (mul_le_mul_of_nonneg_left (normal_change_offset hr.le hr'.le) (by norm_num))

end Dar.Boundary.Intersection
