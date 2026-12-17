module

public import Dar.IntersectionRays
public import Dar.FaceSlide

@[expose] public section

/-!
# Energy of the pullback near the edge

Dividing the two-point inequality by the squared step gives an
operator bound for the pullback from the second normal sphere.
The constants in this estimate are independent of the offset radius.
-/

open MeasureTheory Set ConvexBody Filter Topology Metric
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary.Intersection
open Competitor

variable {n : ℕ} {K L C Y : ConvexBody (E n)} {t r β : ℝ} {x y z o : E n} {u v : U n}

variable {b : ℝ}

private theorem along_ray {F : E n → E n} (hd : DifferentiableAt ℝ F x) (w : E n) :
    HasDerivAt (fun a : ℝ => F (x+a • w)) (fderiv ℝ F x w) 0 := by
  have h : HasDerivAt (fun a : ℝ => x+a • w) w 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x
  have hh : HasFDerivAt F (fderiv ℝ F x) (x+(0:ℝ) • w) := by
    rw [zero_smul,add_zero]
    exact hd.hasFDerivAt
  exact hh.comp_hasDerivAt _ h

private theorem derivative_bound {F G : E n → E n} (hf : DifferentiableAt ℝ F x)
    (hg : DifferentiableAt ℝ G x) (c : ℝ)
    (hh : ∀ᶠ z in 𝓝 x, c*‖F z-F x‖^2 ≤ 2*⟪G z-G x,z-x⟫) (w : E n) :
    c*‖fderiv ℝ F x w‖^2 ≤ 2*⟪fderiv ℝ G x w,w⟫ := by
  have ha := (hasDerivAt_iff_tendsto_slope_zero.mp (along_ray hf w)).norm.pow 2
  have hb := (hasDerivAt_iff_tendsto_slope_zero.mp (along_ray hg w)).inner
    (𝕜:=ℝ) (tendsto_const_nhds (x:=w))
  have ht : Tendsto (fun a : ℝ => x+a • w) (𝓝[≠] 0) (𝓝 x) := by
    simpa using (show Continuous (fun a : ℝ => x+a • w) by fun_prop).continuousWithinAt
      (x:=0) (s:={0}ᶜ) |>.tendsto
  apply le_of_tendsto_of_tendsto (ha.const_mul c) (hb.const_mul 2)
  filter_upwards [ht.eventually hh,self_mem_nhdsWithin] with a h₁ h₂
  change a ≠ 0 at h₂
  simp only [zero_add,zero_smul,add_zero,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_left]
  rw [add_sub_cancel_left,real_inner_smul_right] at h₁
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero h₂)
  field_simp
  simp only [mul_assoc,mul_div_cancel_left₀ _ h₂]
  linarith

variable [NeZero n]

theorem Match.differential (m : Match K L C o β u v x y b)
    (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (ht : 0 < t) (he : L = Y+t • unitBall n) (ho : o ∈ interior (C : Set (E n)))
    (hβ : 1 ≤ β) (hr : 0 < r) (hd : DifferentiableAt ℝ (transfer C Y t) (x+r • u.val))
    (hg : DifferentiableAt ℝ (gauss C) (x+r • u.val)) (w : E n) :
    t*b * ‖fderiv ℝ (transfer C Y t) (x+r • u.val) w‖^2 ≤
      2*⟪shape C (x+r • u.val) w,w⟫ := by
  apply derivative_bound hd hg
  let S := {z | 0 < coreDist C z}
  have hs : IsOpen S := isOpen_lt continuous_const (coreDist_continuous C)
  have hx : x+r • u.val ∈ S := by
    change 0 < coreDist C _
    rwa [coreDist_ray m.first hr.le]
  have hdir := (Face.continuousOn_direction (Y:=C) (S:=S) (fun _ h => h)).continuousAt
    (hs.mem_nhds hx)
  have hgap := (continuous_gap K C o β).continuousAt.comp hdir
  have hp : 0 < gap K C o β (gaussDirection C (x+r • u.val)) := by
    rw [Face.direction_ray m.first hr,gap_eq m.first m.witness]
    exact m.strict
  filter_upwards [hs.mem_nhds hx,hgap.tendsto.eventually (lt_mem_nhds hp)] with z hz hz'
  obtain ⟨y',b',m'⟩ := exists_match hi ht he ho hβ (Face.direction_bundle hz) hz'
  have hh := m.two_point m' ht he hr hz
  dsimp only at hh
  rwa [Face.direction_decomp hz] at hh

end Dar.Boundary.Intersection
