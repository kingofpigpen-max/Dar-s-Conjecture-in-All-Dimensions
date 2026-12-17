module

public import Dar.LocalComparison
public import Dar.ScaleShape
public import Dar.ScaleSurface
public import Dar.CurvatureShift

@[expose] public section

/-!
# Change of origin and scale in the local comparison

A translation leaves the field on the normal sphere unchanged.
Dilation multiplies area by the power n−1 and divides each of the
k curvature factors by the radius.
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal Manifold
namespace Dar.Boundary.Smoothing
open Competitor Vanishing

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)}
  {S : Set (U n)} {c : ℝ}

theorem action_shift (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    (hS : MeasurableSet S) (a : E n) (Y : ConvexBody (E n)) (q : U n → ℝ) (ω : U n → Blade n k) :
    action (a +ᵥ K) (a +ᵥ Y) q S ω = action K Y q S ω := by
  let g := fun z : U n × E n => (z.1,a+z.2)
  have hg : MeasurableEmbedding g :=
    MeasurableEmbedding.id.prodMap (Homeomorph.addLeft a).measurableEmbedding
  have hi' : (interior (↑(a +ᵥ K) : Set (E n))).Nonempty := by
    rw [coe_vadd,interior_vadd]; exact hi.image _
  have he : joint (a +ᵥ K) = (joint K).map g := by
    have hm := ae_pair hn hi'
    rw [← (surf_shift K a).map_eq] at hm
    rw [joint,joint,← (surf_shift K a).map_eq,
      hm.map_map_of_aemeasurable (surf_shift K a).measurable.aemeasurable,
      hg.measurable.aemeasurable.map_map_of_aemeasurable (ae_pair hn hi)]
    apply Measure.map_congr
    filter_upwards [ae_shift hn hi a] with x hx
    exact Prod.ext hx rfl
  rw [action,action,he,Measure.restrict_map hg.measurable (hS.preimage measurable_fst),
    hg.integral_map]
  change (∫ z in Prod.fst ⁻¹' S,
      q z.1 * ⟪curvature (a +ᵥ Y) k (a+z.2) (ω z.1),ω z.1⟫ ∂joint K) = _
  simp only [curvature,shape_vadd]

theorem action_dilate (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    (hS : MeasurableSet S) (hc : 0 < c) (Y : ConvexBody (E n)) (q : U n → ℝ)
    (ω : U n → Blade n k) (hk : k ≤ n-1) :
    action (c • K) (c • Y) q S ω = c^(n-1-k) * action K Y q S ω := by
  have hg : MeasurableEmbedding (dilatePoint (n:=n) c) :=
    MeasurableEmbedding.id.prodMap (Homeomorph.smulOfNeZero c hc.ne').measurableEmbedding
  rw [action,action,dilate_joint hn hc hi,Measure.restrict_smul,
    Measure.restrict_map hg.measurable (hS.preimage measurable_fst),integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul,hg.integral_map,
    pow_sub₀ c hc.ne' hk,mul_assoc,← inv_pow]
  congr 1
  rw [← integral_const_mul]
  change (∫ z in Prod.fst ⁻¹' S,
      q z.1 * ⟪curvature (c • Y) k (c • z.2) (ω z.1),ω z.1⟫ ∂joint K) = _
  apply integral_congr_ae
  filter_upwards with z
  rw [curvature_dilate hc,smul_apply,real_inner_smul_left,mul_left_comm]

theorem action_scale_weight (K Y : ConvexBody (E n)) (q : U n → ℝ) (S : Set (U n))
    (ω : U n → Blade n k) (c : ℝ) :
    action K Y (fun u => c*q u) S ω = c * action K Y q S ω := by
  simp only [action,mul_assoc,integral_const_mul]

end Dar.Boundary.Smoothing
