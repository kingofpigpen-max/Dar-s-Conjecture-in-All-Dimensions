module

public import Dar.SmoothAreaDensity
public import Dar.FormWeightedMap
public import Dar.FormNormalMinimum
public import Dar.ActionContinuity

@[expose] public section

/-!
# Curvature energy in smooth normal coordinates

Pushing the joint measure to the sphere accounts for the determinant
of the tangential Hessian. The inverse Hessian in the quadratic form
is exactly the derivative of the outer normal.
-/

open Set ConvexBody Filter Topology TopologicalSpace MeasureTheory Module TauCeti
open scoped RealInnerProductSpace Pointwise ENNReal Manifold
namespace Dar.Boundary.Smoothing
open Competitor Forms Forms.Projective Forms.Projective.Pole Vanishing

variable {n k : ℕ} [Fact (finrank ℝ (E (n+1+1)) = n+1+1)]
  (o : Orientation ℝ (E (n+1+1)) (Fin (n+1+1)))
  {K Y : ConvexBody (E (n+1+1))} {s : ℝ} {S : Set (U (n+1+1))}

private noncomputable def graph (K : ConvexBody (E (n+1+1))) (u : U (n+1+1)) :=
  (u,SmoothSummand.point K u.val)

omit [Fact (finrank ℝ (E (n+1+1)) = n+1+1)] in
private theorem graph_embedding (hk : K.IsC2Plus) : MeasurableEmbedding (graph K) := by
  have hc : Continuous (graph K) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact continuousAt_id.prodMk ((SmoothSummand.point_smooth hk u).continuousAt.comp
      continuous_subtype_val.continuousAt)
  exact (hc.isClosedEmbedding (fun _ _ h => congrArg Prod.fst h)).measurableEmbedding

private theorem joint_graph (hk : K.IsC2Plus) (hi : (interior (K : Set (E (n+1+1)))).Nonempty) :
    joint K = ((roundMeasure (E (n+1+1)) n).withDensity
      (fun u => ENNReal.ofReal (hessian (K.innerSupportFun ∘ lift o u) 0).det)).map (graph K) := by
  rw [← area_density o hk,← joint_fst (by omega) hi,Measure.map_map (graph_embedding hk).measurable
    measurable_fst]
  refine Measure.map_id.symm.trans ?_
  apply Measure.map_congr
  filter_upwards [joint_bundle (by omega) hi] with z hz
  exact Prod.ext rfl (SmoothSummand.unique hk z.1 z.2 hz)

theorem normalAction_eq_action (hk : K.IsC2Plus) (hs : 0 < s) (he : K = Y+s • unitBall (n+1+1))
    (hi : (interior (K : Set (E (n+1+1)))).Nonempty) (hS : MeasurableSet S)
    (F : E (n+1+1) → ℝ) (ω : U (n+1+1) → Blade (n+1+1) (k+1)) :
    normalAction o F K.innerSupportFun S ω =
      action K Y (fun u => onSphere F u ^ (k+2)) S ω := by
  have hd : ∀ᵐ z ∂joint K, DifferentiableAt ℝ (gauss Y) z.2 := by
    rw [he] at hi ⊢
    exact gauss_ae_joint (by omega) hs hi
  have hm := (density_continuous o hk).measurable.ennreal_ofReal
  rw [joint_graph o hk hi,(graph_embedding hk).ae_map_iff,ae_withDensity_iff hm] at hd
  rw [action,joint_graph o hk hi,(graph_embedding hk).setIntegral_map,
    show graph K ⁻¹' (Prod.fst ⁻¹' S) = S from rfl,restrict_withDensity hS,
    integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    normalAction]
  apply setIntegral_congr_ae hS
  filter_upwards [hd] with u hu
  intro _
  dsimp only [normalDensity,graph]
  rw [weightedPair_map,ENNReal.toReal_ofReal (density_nonneg o hk u),smul_eq_mul,mul_left_comm]
  by_cases hz : (hessian (K.innerSupportFun ∘ lift o u) 0).det = 0
  · rw [hz,zero_mul,zero_mul]
  have hdu := hu (ENNReal.ofReal_ne_zero_iff.mpr (lt_of_le_of_ne (density_nonneg o hk u) (Ne.symm hz)))
  rw [curvature,shape_inverse o hk hs he (SmoothSummand.supporting hk u) hdu]
  rfl

end Dar.Boundary.Smoothing
