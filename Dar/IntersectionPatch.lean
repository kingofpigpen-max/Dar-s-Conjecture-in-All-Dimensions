module

public import Dar.IntersectionBlade
public import Dar.IntersectionJoin
public import Dar.IntersectionEdge
public import Dar.RollingLocal
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

/-!
# The transferred normal on the part inherited from the second body

On this part the projection is locally the projection to the second
body. Thus the transferred normal equals the Gauss map on a whole
neighborhood. Its pullback satisfies the sharp quadratic estimate.
-/

open MeasureTheory Set ConvexBody Filter Topology Metric
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary.Intersection
open Competitor

variable {n : ℕ} {K L C Y : ConvexBody (E n)} {t r β : ℝ} {x y z o : E n} {u v : U n}

theorem positive_cauchy {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A : V →L[ℝ] V} (ha : A.IsPositive) (x y : V) :
    ⟪x,A y⟫^2 ≤ ⟪A x,x⟫ * ⟪A y,y⟫ := by
  have he (t : ℝ) : 0 ≤ ⟪A x,x⟫ * (t*t) + (2*⟪x,A y⟫)*t + ⟪A y,y⟫ := by
    have h₀ : 0 ≤ ⟪A (t • x + y),t • x + y⟫ := ha.2 _
    rw [map_add,map_smul,inner_add_left,inner_add_right,inner_add_right,
      real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
      real_inner_smul_right,ha.inner_left_eq_inner_right x y,real_inner_comm x (A y)] at h₀
    linarith
  have h := discrim_le_zero he
  unfold discrim at h
  linarith

theorem transfer_patch (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (ht : 0 < t) (he : L = Y+t • unitBall n) (hr : 0 < r)
    (hz : (u,z) ∈ bundle (L+r • unitBall n)) (hp : (u,z) ∈ patch K r) :
    transfer C Y t =ᶠ[𝓝 z] gauss C := by
  have h₀ : 0 < coreDist L z := by rwa [coreDist_eq hr.le hz]
  filter_upwards [nearest_patch hi hr.le hz hp,gauss_patch hi hr.le hz hp,
    (coreDist_continuous L).continuousAt.eventually_const_lt h₀] with w hw hg hc
  rw [transfer,hw,hg]
  subst L
  exact rollingNormal_eq ht (gauss_bundle hc)

theorem transfer_ae_sector [NeZero n] (hn : 2 ≤ n)
    (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (hC : (interior (C : Set (E n))).Nonempty)
    (ht : 0 < t) (he : L = Y+t • unitBall n) (hr : 0 < r) :
    ∀ᵐ z ∂joint (C+r • unitBall n), z.1 ∈ sectorL K L C →
      transfer C Y t =ᶠ[𝓝 z.2] gauss C := by
  have hL := hC.mono (interior_mono (hi.subset.trans inter_subset_right))
  have hlt := hL.mono (interior_mono (parallel_subset L r))
  have hs : MeasurableSet (Prod.fst ⁻¹' sectorL K L C : Set (U n × E n)) :=
    measurable_fst (measurable_sectorL _ _ _)
  apply (ae_restrict_iff' hs).mp
  rw [joint_parallel_sector hn hi hC ⟨t,Y,ht,he⟩ hr.le]
  filter_upwards [ae_mono Measure.restrict_le_self (joint_bundle hn hlt),
    ae_restrict_mem (measurable_patch K r)] with z hz hp
  exact transfer_patch hi ht he hr (u:=z.1) hz hp

theorem gap_strict (ho : o ∈ interior (C : Set (E n))) (hβ : 1 ≤ β)
    (hp : 0 < gap K C o β u) : h C u < h K u := by
  have h₀ := interior_lt_h ho u
  unfold gap h at hp
  rw [innerSupportFun_vadd,innerSupportFun_vadd,inner_neg_left] at hp
  unfold h at *
  linarith [mul_nonneg (sub_nonneg.mpr hβ) (sub_nonneg.mpr h₀.le)]

theorem sharp_bound {k : ℕ} {f g : ℝ} (hf : 0 < f) (hg : f ≤ g)
    (h₀ : 0 < coreDist C z) (hd : DifferentiableAt ℝ (gauss C) z)
    (hp : transfer C Y t =ᶠ[𝓝 z] gauss C) (ω ξ : Blade n k) :
    f^(k+1) * ⟪ω,exteriorPower.map k (fderiv ℝ (transfer C Y t) z).toLinearMap ξ⟫^2 ≤
      g^(k+1) * ⟪curvature C k z ω,ω⟫ * ⟪curvature C k z ξ,ξ⟫ := by
  rw [hp.fderiv_eq,mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ hf.le hg _) (positive_cauchy (curvature_positive h₀ hd k) ω ξ)
    (sq_nonneg _) (pow_nonneg (hf.le.trans hg) _)

end Dar.Boundary.Intersection
