module

public import Dar.AnnulusTransfer

@[expose] public section

/-!
# The gauge and gradient parameters on rays of a parallel body
-/

open MeasureTheory Metric Convex ConvexBody Filter Set Topology
open scoped Pointwise ENNReal RealInnerProductSpace

namespace Dar.Boundary

open Competitor

noncomputable section

variable {n : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {a b s : ℝ}

def ψ (K : ConvexBody (E n)) (x : E n) (t : ℝ) := (t * ⟪(normal K x).val,x⟫) • x

def annulus (K : ConvexBody (E n)) (a b : ℝ) :=
  {y | ‖gradient (potential K) y‖ ∈ Icc a b}

def gaugeBand (K : ConvexBody (E n)) (a b : ℝ) :=
  {y | gauge (K : Set (E n)) y ∈ Icc a b}

variable (hn : 2 ≤ n) (hi : (0:E n) ∈ interior (K : Set (E n))) (hs : 0 < s)
  (he : K = Y+s • unitBall n) (ha : 0 < a) {g : E n → ℝ}

include hi hs he in
theorem rolling_height {x : E n} (hx : x ∈ frontier (K : Set (E n))) :
    ⟪rollingNormal Y s x,x⟫ = ⟪(normal K x).val,x⟫ := by
  subst K
  rw [rollingNormal_on_frontier hs ⟨0,hi⟩ hx]

def gradientParameter (hi : (0:E n) ∈ interior (K : Set (E n))) (hs : 0 < s)
    (he : K = Y+s • unitBall n) : RadialParameter K where
  height x := ⟪rollingNormal Y s x,x⟫
  scale x := ⟪rollingNormal Y s x,x⟫
  level x := ‖gradient (potential K) x‖
  height_cont := (rollingNormal_lipschitz Y s).continuous.inner continuous_id
  scale_cont := (rollingNormal_lipschitz Y s).continuous.inner continuous_id
  level_cont := (potential_lipschitz hi hs he).choose_spec.continuous.norm
  height_eq := fun _ hx => rolling_height hi hs he hx
  scale_pos x hx := by rw [rolling_height hi hs he hx]; exact normal_inner_pos hi hx
  level_eq x hx t ht := by
    have hp := normal_inner_pos hi hx
    rw [rolling_height hi hs he hx,gradient_ray hi hs he hx (mul_pos ht hp),
      mul_div_cancel_right₀ _ hp.ne',norm_smul,Real.norm_of_nonneg ht.le,
      mem_sphere_zero_iff_norm.mp (normal K x).property,mul_one]

def gaugeParameter (hi : (0:E n) ∈ interior (K : Set (E n))) (hs : 0 < s)
    (he : K = Y+s • unitBall n) : RadialParameter K where
  height x := ⟪rollingNormal Y s x,x⟫
  scale _ := 1
  level x := gauge (K : Set (E n)) x
  height_cont := (rollingNormal_lipschitz Y s).continuous.inner continuous_id
  scale_cont := continuous_const
  level_cont := continuous_gauge K.convex (mem_interior_iff_mem_nhds.mp hi)
  height_eq := fun _ hx => rolling_height hi hs he hx
  scale_pos _ _ := one_pos
  level_eq x hx t ht := by
    rw [mul_one,gauge_smul_of_nonneg ht.le,
      (gauge_eq_one_iff_mem_frontier K.convex (mem_interior_iff_mem_nhds.mp hi)).mpr hx,
      smul_eq_mul,mul_one]

include hi hs he in
theorem gradient_push {x : E n} (hx : x ∈ frontier (K : Set (E n))) (t : ℝ) :
    (gradientParameter hi hs he).push (x,t) = ψ K x t := by
  change (t * ⟪rollingNormal Y s x,x⟫) • x = _
  rw [rolling_height hi hs he hx,ψ]

include hi hs he in
theorem gradient_jac {x : E n} (hx : x ∈ frontier (K : Set (E n))) (t : ℝ) :
    (gradientParameter hi hs he).jac (x,t) = ⟪(normal K x).val,x⟫^(n+1) * t^(n-1) := by
  change ⟪rollingNormal Y s x,x⟫ * ⟪rollingNormal Y s x,x⟫^n * t^(n-1) = _
  rw [rolling_height hi hs he hx,pow_succ']

include hi hs he in
theorem gauge_push (p : E n × ℝ) :
    (gaugeParameter hi hs he).push p = p.2 • p.1 := by
  change (p.2 * 1) • p.1 = _
  rw [mul_one]

include hi hs he in
theorem gauge_jac {x : E n} (hx : x ∈ frontier (K : Set (E n))) (t : ℝ) :
    (gaugeParameter hi hs he).jac (x,t) = ⟪(normal K x).val,x⟫ * t^(n-1) := by
  change ⟪rollingNormal Y s x,x⟫ * (1:ℝ)^n * t^(n-1) = _
  rw [rolling_height hi hs he hx,one_pow,mul_one]

end

end Dar.Boundary
