module

public import Dar.BallMeasure
public import Dar.ParallelOrder

@[expose] public section

/-!
# A lower bound by spherical energy

Apply the summand comparison to the ball of half the available
radius. The remainder has interior, including when the original core
is lower dimensional.
-/

open MeasureTheory Set ConvexBody Filter Topology TopologicalSpace TauCeti
open scoped Pointwise RealInnerProductSpace ENNReal Manifold

namespace Dar.Boundary
open Competitor Vanishing

variable {n k : ℕ} [NeZero n] {s : ℝ} {K A : ConvexBody (E n)}

omit [NeZero n] in
theorem half_ball_sum (hs : 0 < s) (he : K = A+s • unitBall n) :
    K = A+(s/2) • unitBall n+(s/2) • unitBall n := by
  apply eq_iff_forall_innerSupportFun_sphere_eq.mpr
  intro u
  rw [he]
  simp only [innerSupportFun_add,innerSupportFun_smul hs.le,
    innerSupportFun_smul (show 0 ≤ s/2 by positivity)]
  ring

theorem ball_order (hn : 2 ≤ n) (hk : k ≤ n)
    (hi : (interior (K : Set (E n))).Nonempty)
    (hs : 0 < s) (he : K = A+s • unitBall n)
    {f : U n → ℝ} (hf : Continuous f) (hp : ∀ u, 0 ≤ f u) (v : Blade n k) :
    curvatureValue ((s/2) • unitBall n) 0 f v ≤ curvatureValue K A f v := by
  have ht : 0 < s/2 := by positivity
  have hj := full_ball n ht
  have hfull : (interior (↑(A+(s/2) • unitBall n) : Set (E n))).Nonempty := by
    rw [add_comm]
    exact Ellipsoid.full_add hj A
  have h := summand_curvatureValue hn hk hj ht (by rw [zero_add]) hfull hf hp v
    (Y := 0)
  rw [zero_add,add_comm ((s/2) • unitBall n),← half_ball_sum hs he,
    curvatureValue_core hi ht.le ht (half_ball_sum hs he)] at h
  exact h

theorem ball_compact_order (hn : 2 ≤ n) (hk : k ≤ n)
    (hi : (interior (K : Set (E n))).Nonempty)
    (hs : 0 < s) (he : K = A+s • unitBall n)
    {S : Set (U n)} (hS : IsCompact S) {q : U n → ℝ} (hq : Continuous q)
    (hp : ∀ u ∈ S, 0 ≤ q u) {v : U n → Blade n k} (hv : ContinuousOn v S) :
    (∫ z in Prod.fst ⁻¹' S, q z.1 *
      ⟪curvature 0 k z.2 (v z.1),v z.1⟫ ∂joint ((s/2) • unitBall n)) ≤
      ∫ z in Prod.fst ⁻¹' S, q z.1 * ⟪curvature A k z.2 (v z.1),v z.1⟫ ∂joint K := by
  let : Nonempty (U n × E n) := ⟨(normal K 0,0)⟩
  have ht : 0 < s/2 := by positivity
  have hj := full_ball n ht
  have := joint_finite hn hi
  have := joint_finite hn hj
  let μ := (joint K).map Prod.fst
  have ha : (joint K).map Prod.fst ≪ μ := Measure.AbsolutelyContinuous.rfl
  have hb : (joint ((s/2) • unitBall n)).map Prod.fst ≪ μ := by
    apply Measure.absolutelyContinuous_of_le
    unfold μ
    rw [half_ball_sum hs he,add_comm]
    exact joint_mono hn hj _
  have hA : Integrable (fun z => curvature A k z.2) (joint K) := by
    rw [he] at hi ⊢
    exact integrable_curvature_joint hn hs hi k
  have hB : Integrable (fun z => curvature 0 k z.2) (joint ((s/2) • unitBall n)) := by
    simpa only [zero_add] using integrable_curvature_joint (Y := 0) hn ht
      (by rwa [zero_add]) k
  obtain ⟨X,hx⟩ := Over.exists_density (W := CurvatureOp n k) measurable_fst ha hA
  obtain ⟨Y,hy⟩ := Over.exists_density (W := CurvatureOp n k) measurable_fst hb hB
  have h := curvature_density_order hn hj hi hb ha hy hx
    (fun _ hf hp => ball_order hn hk hi hs he hf hp)
  rw [← one_mul (∫ z in Prod.fst ⁻¹' S, q z.1 *
    ⟪curvature 0 k z.2 (v z.1),v z.1⟫ ∂joint ((s/2) • unitBall n))]
  refine Over.bounded_test (V := Blade n k) measurable_fst hA hB ?_ hS.measurableSet
    (continuousOn_iff_continuous_domRestrict.mp hq.continuousOn).stronglyMeasurable
    (hS.exists_bound_of_continuousOn hq.continuousOn) hp
    (continuousOn_iff_continuous_domRestrict.mp hv).stronglyMeasurable
    (hS.exists_bound_of_continuousOn hv)
  intro T hT x
  rw [one_mul,← (hy.test x).sets T hT,← (hx.test x).sets T hT]
  exact integral_mono_ae (hy.test x).target.integrableOn (hx.test x).target.integrableOn
    (ae_restrict_of_ae (h.mono fun _ hu => hu x))

end Dar.Boundary
