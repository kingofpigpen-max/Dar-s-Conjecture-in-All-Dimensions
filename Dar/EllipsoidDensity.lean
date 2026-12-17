module

public import Dar.EllipsoidMixed
public import Dar.CurvatureLower
public import Dar.NormalTest
public import Mathlib.Analysis.InnerProductSpace.Trace

@[expose] public section

/-!
# Testing curvature densities by ellipsoids

A continuous scalar weight and an exterior radius operator test the
density at each normal. Disintegration gives precisely the coefficient
of the corresponding area polynomial.
-/

open MeasureTheory Metric Set ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace Dar.Boundary.Ellipsoid
open Competitor ContinuousLinearMap

variable {n : ℕ} {T : E n →L[ℝ] E n} {u : U n} {x y : E n}


variable {k : ℕ}

/-- Trace against a positive operator preserves the order of quadratic forms. -/
theorem pair_mono {D X Y : CurvatureOp n k} (hd : D.IsPositive) {a b : ℝ}
    (h : ∀ x, a * ⟪X x,x⟫ ≤ b * ⟪Y x,x⟫) :
    a * pair D X ≤ b * pair D Y := by
  have hp := hd.toLinearMap
  let e := hp.isSymmetric.eigenvectorBasis (rfl : Module.finrank ℝ (Blade n k) = _)
  let eig := hp.isSymmetric.eigenvalues (rfl : Module.finrank ℝ (Blade n k) = _)
  unfold pair
  rw [traceCLM_comp_comm D X,traceCLM_comp_comm D Y,TauCeti.traceCLM_apply,
    TauCeti.traceCLM_apply,LinearMap.trace_eq_sum_inner _ e,LinearMap.trace_eq_sum_inner _ e,
    Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have he : D (e i) = eig i • e i := hp.isSymmetric.apply_eigenvectorBasis rfl i
  change a * ⟪e i,X (D (e i))⟫ ≤ b * ⟪e i,Y (D (e i))⟫
  rw [he,map_smul,map_smul]
  rw [real_inner_smul_right (e i) (X (e i)) (eig i),real_inner_smul_right (e i) (Y (e i)) (eig i),
    real_inner_comm (X (e i)),real_inner_comm (Y (e i)),mul_left_comm a,mul_left_comm b]
  exact mul_le_mul_of_nonneg_left (h (e i)) (hp.nonneg_eigenvalues rfl i)

theorem test_positive (h : Function.Injective T) (u : U n) (k : ℕ) :
    (test T k u).IsPositive :=
  (LinearMap.isPositive_toContinuousLinearMap_iff _).mpr
    (Wedge.positive (radius_positive (nonzero h u)).toLinearMap k)

variable [NeZero n] {K Y : ConvexBody (E n)} {s : ℝ}
  {η : Measure (U n)} [IsFiniteMeasure η] {X : U n → CurvatureOp n k}

private theorem integral_linear {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [MeasurableSpace I] {μ : Measure I} {a : I → V}
    (q : V →L[ℝ] ℝ) (ha : Integrable a μ) :
    q (∫ i, a i ∂μ) = ∫ i, q (a i) ∂μ := (q.integral_comp_comm ha).symm

set_option maxHeartbeats 600000 in
theorem over_coefficient (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    (hs : 0 < s) (he : K = Y+s • unitBall n) (h : Function.Injective T)
    {f : U n → ℝ} (hf : Continuous f) (ha : (joint K).map Prod.fst ≪ η)
    (hx : CurvatureDensity η K Y k X) :
    Integrable (fun u => pair (test T k u) (X u) * f u) η ∧
    (∫ u, pair (test T k u) (X u) * f u ∂η) = coefficient T K Y f k := by
  let : Nonempty (U n × E n) := ⟨(normal K 0,0)⟩
  let : IsFiniteMeasure (joint K) := joint_finite hn hi
  let g := fun z : U n × E n => pair (test T k z.1) (curvature Y k z.2) * f z.1
  have hm : Measurable g := ((pair_continuous n k).measurable.comp
    (((continuous_test h k).measurable.comp measurable_fst).prodMk
      ((measurable_curvature Y k).comp measurable_snd))).mul (hf.measurable.comp measurable_fst)
  have hg : Integrable g (joint K) :=
    (integrable_map_measure hm.aestronglyMeasurable (ae_pair hn hi)).mpr
      (pair_integrable hn hs hi he h k hf)
  have hv := Over.fiber_density measurable_fst ha hg
  have H : (fun u => pair (test T k u) (X u) * f u) =ᵐ[η]
      fun u => ∫ z, g z ∂Over.fiber η (joint K) Prod.fst u := by
    filter_upwards [Over.fiber_projection η (joint K) measurable_fst,
      hx.unique (Over.fiber_density measurable_fst ha hx.source),
      Over.fiber_integrable η measurable_fst hx.source] with u hu heq hi'
    let q : CurvatureOp n k →L[ℝ] ℝ := (TauCeti.traceCLM ℝ (Blade n k)).comp
      (compL ℝ (Blade n k) (Blade n k) (Blade n k) (test T k u))
    rw [heq]
    change q (∫ z, curvature Y k z.2 ∂Over.fiber η (joint K) Prod.fst u) * f u = _
    rw [integral_linear (V := CurvatureOp n k) q hi',← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [hu] with z hz
    dsimp only [g]
    rw [hz]
    rfl
  refine ⟨hv.target.congr H.symm,?_⟩
  have hv' := hv.sets univ MeasurableSet.univ
  rw [preimage_univ,setIntegral_univ,setIntegral_univ] at hv'
  rw [integral_congr_ae H,hv',joint,integral_map (ae_pair hn hi) hm.aestronglyMeasurable]
  rfl

end Dar.Boundary.Ellipsoid
