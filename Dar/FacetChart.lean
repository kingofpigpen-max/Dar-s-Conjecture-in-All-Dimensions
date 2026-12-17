module

public import Dar.FacetShape

@[expose] public section

/-!
# Positive-degree densities on facets

Disintegration gives the vanishing result with respect to any
finite measure dominating the normal marginal. No identification
of the atoms of that measure is needed.
-/

open Module MeasureTheory Set ConvexBody
open scoped RealInnerProductSpace Pointwise

namespace Dar.Boundary
open Competitor

variable {n k r : ℕ} [NeZero n] {s t w : ℝ} {A B K L : ConvexBody (E n)}
  {η : Measure (U n)} [IsFiniteMeasure η] {X Y D : U n → CurvatureOp n k}

theorem density_facet (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    (hs : 0 < s) (he : K = A+s • unitBall n) (hl : HasPart L K)
    (ha : (joint K).map Prod.fst ≪ η) (hk : 0 < k) (hx : CurvatureDensity η K A k X) :
    ∀ᵐ u ∂η, finrank ℝ (affineSpan ℝ (exposed (K+L) u)).direction = n-1 → X u = 0 := by
  let : Nonempty (U n × E n) := ⟨(normal K 0,0)⟩
  have := joint_finite hn hi
  have hd : ∀ᵐ z ∂joint K, DifferentiableAt ℝ (gauss A) z.2 := by
    rw [he] at hi ⊢
    exact gauss_ae_joint hn hs hi
  filter_upwards [hx.unique (Over.fiber_density measurable_fst ha hx.source),
    Over.fiber_ae η measurable_fst (joint_bundle hn hi),Over.fiber_ae η measurable_fst hd,
    Over.fiber_projection η (joint K) measurable_fst] with u hu hb hd' hu' hf
  rw [hu]
  apply integral_eq_zero_of_ae
  filter_upwards [hb,hd',hu'] with z hz hz' hzu
  rw [← hzu] at hf
  exact curvature_shape_zero hk (shape_facet hs he hl (u := z.1) hz hz' hf)

theorem onChart_facet (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    (hj : (interior (L : Set (E n))).Nonempty)
    (hs : 0 < s) (he : K = A+s • unitBall n)
    (ht : 0 < t) (hf : L = B+t • unitBall n) (hl : HasPart L K) (hm : HasPart K L)
    (ha : (joint K).map Prod.fst ≪ η) (hb : (joint L).map Prod.fst ≪ η)
    (hc : (joint (K+L)).map Prod.fst ≪ η) (hk : 0 < k)
    (hx : CurvatureDensity η K A k X) (hy : CurvatureDensity η L B k Y)
    (hd : CurvatureDensity η (K+L) (A+L) k D) :
    ∀ᵐ u ∂η, finrank ℝ (affineSpan ℝ (exposed (K+L) u)).direction = n-1 →
      OnChart w r (X u) (Y u) (D u) := by
  let : Nonempty (U n × E n) := ⟨(normal K 0,0)⟩
  have hiD := Ellipsoid.full_add hi L
  have := joint_finite hn hiD
  have heD : K+L = (A+L)+s • unitBall n := by rw [he,add_right_comm]
  have hp : ∀ᵐ z ∂joint (K+L), (curvature (A+L) k z.2).IsPositive := by
    rw [heD] at hiD ⊢
    exact curvature_positive_ae_joint hn hs hiD _
  have hy' := density_facet hn hj ht hf hm hb hk hy
  rw [add_comm L K] at hy'
  filter_upwards [density_facet hn hi hs he hl ha hk hx,hy',hd.positive measurable_fst hc hp]
    with u hx' hy'' hp' hdim
  left
  intro v
  rw [hx' hdim,hy'' hdim]
  exact ⟨inner_zero_left _,inner_zero_left _,hp'.inner_nonneg_left _⟩

end Dar.Boundary
