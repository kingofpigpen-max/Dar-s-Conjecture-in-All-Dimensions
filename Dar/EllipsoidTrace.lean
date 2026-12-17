module

public import Dar.EllipsoidPositive
public import Dar.WedgeDeterminant
public import Dar.CurvatureIntegrable
public import TauCeti.Topology.Algebra.Module.Trace

@[expose] public section

/-!
# Coefficients of the area change under addition of an ellipsoid

Pair the exterior power of the radius operator of the ellipsoid with
that of the shape operator of the source. The trace is taken on the
ambient exterior space. Normal components make no contribution.
-/

open MeasureTheory Metric Set ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace Dar.Boundary.Ellipsoid
open Competitor ContinuousLinearMap

variable {n : ℕ} {T : E n →L[ℝ] E n} {u : U n} {x y : E n}


variable {K Y : ConvexBody (E n)} {s t : ℝ}

noncomputable def test (T : E n →L[ℝ] E n) (k : ℕ) (u : U n) : CurvatureOp n k :=
  (exteriorPower.map k (radius T u.val).toLinearMap).toContinuousLinearMap

theorem nonzero (h : Function.Injective T) (u : U n) : T u.val ≠ 0 := by
  rw [← map_zero T]
  exact h.ne (ne_zero_of_mem_unit_sphere u)

theorem continuous_test (h : Function.Injective T) (k : ℕ) :
    Continuous (test T k) := by
  have hc : Continuous (fun u : U n => radius T u.val) :=
    continuous_iff_continuousAt.mpr fun u =>
      (radius_continuousAt (nonzero h u)).comp continuous_subtype_val.continuousAt
  exact (continuous_exteriorPower (V := E n) k).comp hc

noncomputable def pair {k : ℕ} (A B : CurvatureOp n k) : ℝ :=
  TauCeti.traceCLM ℝ (Blade n k) (A.comp B)

theorem pair_continuous (n k : ℕ) :
    Continuous (fun p : CurvatureOp n k × CurvatureOp n k => pair p.1 p.2) :=
  (TauCeti.traceCLM ℝ (Blade n k)).continuous.comp (continuous_fst.clm_comp continuous_snd)

theorem area_multiplier (h : Function.Injective T) (u : U n) (ht : 0 ≤ t)
    (hx : 0 < coreDist Y x) (hd : DifferentiableAt ℝ (gauss Y) x) :
    |(ContinuousLinearMap.id ℝ (E n) + t • (radius T u.val).comp (shape Y x)).det| =
      ∑ k ∈ Finset.range (n+1), t^k * pair (test T k u) (curvature Y k x) := by
  have he := Wedge.multiplier (radius_positive (nonzero h u)).toLinearMap
    (shape_positive hx hd).toLinearMap ht
  rw [show Module.finrank ℝ (E n) = n by simp [E]] at he
  simp only [pair,TauCeti.traceCLM_apply]
  exact he

private theorem compact_integrable {Ω V : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {g : U n × V → ℝ} (hc : Continuous g) {p : Ω → U n} (hp : AEMeasurable p μ)
    {q : Ω → V} (hq : Measurable q) {b : ℝ} (hb : ∀ᵐ x ∂μ, ‖q x‖ ≤ b) :
    Integrable (fun x => g (p x,q x)) μ := by
  obtain ⟨c,hc'⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : V) b))
    |>.exists_bound_of_continuousOn hc.continuousOn
  refine Integrable.of_bound
    (hc.measurable.comp_aemeasurable (hp.prodMk hq.aemeasurable)).aestronglyMeasurable c ?_
  filter_upwards [hb] with x hx
  exact hc' (p x,q x) ⟨mem_univ _,by simpa only [Metric.mem_closedBall,dist_zero_right]⟩

set_option maxHeartbeats 440000 in
theorem pair_integrable [NeZero n] (hn : 2 ≤ n) (hs : 0 < s)
    (hi : (interior (K : Set (E n))).Nonempty) (he : K = Y+s • unitBall n)
    (h : Function.Injective T) (k : ℕ) {f : U n → ℝ} (hf : Continuous f) :
    Integrable (fun x => pair (test T k (normal K x)) (curvature Y k x) * f (normal K x))
      (surf K) := by
  have := surf_finite hn hi
  let g (p : U n × (E n →L[ℝ] E n)) :=
    pair (test T k p.1) (exteriorPower.map k p.2.toLinearMap).toContinuousLinearMap * f p.1
  have hc : Continuous g :=
    ((pair_continuous n k).comp (((continuous_test h k).comp continuous_fst).prodMk
      ((continuous_exteriorPower (V := E n) k).comp continuous_snd))).mul (hf.comp continuous_fst)
  refine compact_integrable hc (ae_normal hn hi) (measurable_shape Y) (b := s⁻¹) ?_
  filter_upwards [ae_frontier K] with x hx'
  have hu := mem_bundle_iff.mpr (normal_spec hi hx')
  rw [he] at hu
  exact shape_bound hs hu

end Dar.Boundary.Ellipsoid
