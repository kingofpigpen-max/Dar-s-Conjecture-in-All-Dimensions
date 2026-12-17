module

public import Dar.ExteriorContinuous
public import Dar.CurvatureHull
public import Dar.RayDifferentiable

@[expose] public section

/-!
# Integrability of the curvature operators

The bound by the reciprocal radius places the shape operators of a
parallel body in a fixed compact ball. Its continuous image under each
exterior power is bounded, uniformly over the whole normal bundle.
-/

open MeasureTheory Set ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace Dar.Boundary
open Competitor

variable {n : ℕ} {Y : ConvexBody (E n)} {u : U n} {x : E n} {s : ℝ}

theorem measurable_shape (Y : ConvexBody (E n)) : Measurable (shape Y) :=
  measurable_fderiv ℝ (gauss Y)

theorem measurable_curvature (Y : ConvexBody (E n)) (k : ℕ) :
    Measurable (curvature Y k) :=
  (continuous_exteriorPower k).measurable.comp (measurable_shape Y)

theorem shape_bound (hs : 0 < s) (hx : (u,x) ∈ bundle (Y+s • unitBall n)) :
    ‖shape Y x‖ ≤ s⁻¹ := by
  by_cases hd : DifferentiableAt ℝ (gauss Y) x
  · have he := coreDist_eq hs.le hx
    simpa only [he] using shape_norm_le (show 0 < coreDist Y x by rwa [he]) hd
  · rw [shape,fderiv_zero_of_not_differentiableAt hd,norm_zero]
    exact (inv_pos.mpr hs).le

/-- The constant depends only on the dimension, degree and radius. -/
theorem curvature_bound (n k : ℕ) (hs : 0 < s) :
    ∃ b : ℝ, ∀ Y : ConvexBody (E n), ∀ z ∈ bundle (Y+s • unitBall n),
      ‖curvature Y k z.2‖ ≤ b := by
  obtain ⟨b,hb⟩ := (isCompact_closedBall (0 : E n →L[ℝ] E n) s⁻¹).exists_bound_of_continuousOn
    (E := CurvatureOp n k)
    (f := fun A : E n →L[ℝ] E n => (exteriorPower.map k A.toLinearMap).toContinuousLinearMap)
    (continuous_exteriorPower (V := E n) k).continuousOn
  refine ⟨b,fun Y z hz => hb (shape Y z.2) ?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact shape_bound hs (u := z.1) hz

theorem integrable_curvature_of_bundle {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {z : Ω → U n × E n} (hs : 0 < s)
    (hz : AEMeasurable z μ) (hb : ∀ᵐ i ∂μ, z i ∈ bundle (Y+s • unitBall n)) (k : ℕ) :
    Integrable (fun i => curvature Y k (z i).2) μ := by
  obtain ⟨b,hb'⟩ := curvature_bound n k hs
  refine Integrable.of_bound (E := CurvatureOp n k) (μ := μ)
    (f := fun i => curvature Y k (z i).2)
    ((measurable_curvature Y k).comp_aemeasurable hz.snd).aestronglyMeasurable b ?_
  exact hb.mono fun _ h => hb' Y _ h

variable [NeZero n]

theorem integrable_curvature (hn : 2 ≤ n) (hs : 0 < s)
    (hi : (interior (↑(Y+s • unitBall n) : Set (E n))).Nonempty) (k : ℕ) :
    Integrable (curvature Y k) (surf (Y+s • unitBall n)) := by
  let := surf_finite hn hi
  exact integrable_curvature_of_bundle hs (ae_pair hn hi)
    ((ae_frontier _).mono fun _ h => mem_bundle_iff.mpr (normal_spec hi h)) k

theorem integrable_curvature_joint (hn : 2 ≤ n) (hs : 0 < s)
    (hi : (interior (↑(Y+s • unitBall n) : Set (E n))).Nonempty) (k : ℕ) :
    Integrable (fun z => curvature Y k z.2) (joint (Y+s • unitBall n)) := by
  let := surf_finite hn hi
  let : IsFiniteMeasure (joint (Y+s • unitBall n)) := by unfold joint; infer_instance
  exact integrable_curvature_of_bundle hs aemeasurable_id (joint_bundle hn hi) k


theorem gauss_ae_joint (hn : 2 ≤ n) (hs : 0 < s)
    (hi : (interior (↑(Y+s • unitBall n) : Set (E n))).Nonempty) :
    ∀ᵐ z ∂joint (Y+s • unitBall n), DifferentiableAt ℝ (gauss Y) z.2 := by
  rw [joint]
  exact (ae_map_iff (ae_pair hn hi)
    (measurable_snd (measurableSet_of_differentiableAt ℝ (gauss Y)))).mpr (gauss_ae_surf hn hs hi)

omit [NeZero n] in
theorem curvature_positive (hx : 0 < coreDist Y x)
    (hd : DifferentiableAt ℝ (gauss Y) x) (k : ℕ) :
    (curvature Y k x).IsPositive :=
  (LinearMap.isPositive_toContinuousLinearMap_iff _).mpr
    (Wedge.positive (shape_positive hx hd).toLinearMap k)

theorem curvature_positive_ae_joint (hn : 2 ≤ n) (hs : 0 < s)
    (hi : (interior (↑(Y+s • unitBall n) : Set (E n))).Nonempty) (k : ℕ) :
    ∀ᵐ z ∂joint (Y+s • unitBall n), (curvature Y k z.2).IsPositive := by
  filter_upwards [gauss_ae_joint hn hs hi,joint_bundle hn hi] with z hd hz
  have h : 0 < coreDist Y z.2 := by rw [coreDist_eq hs.le (u := z.1) hz]; exact hs
  exact curvature_positive h hd k

end Dar.Boundary
