module

public import Dar.SmoothTransport
public import Dar.WedgeMetric
public import Dar.ParallelPatch

@[expose] public section

/-!
# Curvature order for a smooth summand

The change of area compensates for the decrease of the shape operator.
The corresponding comparison holds for every exterior vector, including
those which are not decomposable.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal
namespace Dar.Boundary
open Competitor

variable {n k : ℕ} {K Y B : ConvexBody (E n)} {s : ℝ} {x : E n} {u : U n}

namespace SmoothSummand

theorem curvature_order (hb : B.IsC2Plus) (hs : 0 < s) (hx : (u,x) ∈ bundle (Y+s • unitBall n))
    (hd : DifferentiableAt ℝ (gauss Y) x) (v : Blade n k) :
    ⟪curvature Y k x v,v⟫ ≤
      |(ContinuousLinearMap.id ℝ (E n)+(radius B u.val).comp (shape Y x)).det| *
        ⟪curvature (Y+B) k (x+point B u.val) v,v⟫ := by
  have h₀ : 0 < coreDist Y x := by rw [coreDist_eq hs.le hx]; exact hs
  have hA := (shape_positive h₀ hd).toLinearMap
  have hB := (radius_positive hb u).toLinearMap
  obtain ⟨hp,hd',he⟩ := transport hb hs hx hd (Wedge.metric_det hA hB).ne'
  have hC := (shape_positive hp hd').toLinearMap
  exact Wedge.metric hA hB hC (congrArg ContinuousLinearMap.toLinearMap he) k v

end SmoothSummand

variable [NeZero n]

/-- The normal integral of a scalar test of the shape operator. -/
noncomputable def curvatureValue (K Y : ConvexBody (E n)) (f : U n → ℝ) (v : Blade n k) : ℝ :=
  ∫ x, ⟪curvature Y k x v,v⟫ * f (normal K x) ∂surf K

theorem integrable_shape_test (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    (hs : 0 < s) (he : K = Y+s • unitBall n)
    {G : U n × (E n →L[ℝ] E n) → ℝ} (hG : Continuous G) :
    Integrable (fun x => G (normal K x,shape Y x)) (surf K) := by
  let := surf_finite hn hi
  obtain ⟨b,hb⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : E n →L[ℝ] E n) s⁻¹))
    |>.exists_bound_of_continuousOn hG.continuousOn
  refine Integrable.of_bound (hG.measurable.comp_aemeasurable
    ((ae_normal hn hi).prodMk (measurable_shape Y).aemeasurable)).aestronglyMeasurable b ?_
  filter_upwards [ae_frontier K] with x hx
  apply hb _ ⟨mem_univ _,?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  subst K
  exact shape_bound hs (mem_bundle_iff.mpr (normal_spec hi hx))

theorem integrable_curvature_value (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    (hs : 0 < s) (he : K = Y+s • unitBall n) {f : U n → ℝ} (hf : Continuous f)
    (v : Blade n k) :
    Integrable (fun x => ⟪curvature Y k x v,v⟫ * f (normal K x)) (surf K) := by
  have h : Continuous (fun A : CurvatureOp n k => ⟪A v,v⟫) := by fun_prop
  exact integrable_shape_test hn hi hs he
    (G := fun p => ⟪exteriorPower.map k p.2.toLinearMap v,v⟫ * f p.1)
    ((h.comp ((continuous_exteriorPower k).comp continuous_snd)).mul (hf.comp continuous_fst))

namespace SmoothSummand

theorem order (hn : 2 ≤ n) (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) (h₀ : 0 ∈ B) (hb : B.IsC2Plus)
    {f : U n → ℝ} (hf : Continuous f) (hpos : ∀ u, 0 ≤ f u) (v : Blade n k) :
    curvatureValue K Y f v ≤ curvatureValue (K+B) (Y+B) f v := by
  obtain ⟨c,hc⟩ := point_lipschitz hb
  have hj : (0 : E n) ∈ interior (↑(K+B) : Set (E n)) := by
    simpa only [one_smul] using interior_add_summand hi h₀ 1
  have he' : K+B = (Y+B)+s • unitBall n := by rw [he,add_right_comm]
  let g := fun x => ⟪curvature (Y+B) k x v,v⟫ * f (gaussDirection (Y+B) x)
  have hgm : Measurable g :=
    (measurable_curvature_test _ _).mul (hf.measurable.comp (measurable_gaussDirection _))
  have hgb : ∃ b : ℝ, ∀ x ∈ frontier (↑(K+B) : Set (E n)), ‖g x‖ ≤ b := by
    obtain ⟨b,hb⟩ := curvature_test_bound (Y+B) hs v
    obtain ⟨a,ha⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    refine ⟨‖b‖ * a,fun x hx => ?_⟩
    have hm := mem_bundle_iff.mpr (normal_spec ⟨0,hj⟩ hx)
    rw [he'] at hm
    unfold g
    rw [norm_mul]
    exact mul_le_mul ((hb _ hm).trans (Real.le_norm_self _))
      (ha _ (mem_univ _)) (norm_nonneg _) (norm_nonneg _)
  have hJ : curvatureValue (K+B) (Y+B) f v = ∫ x, g x ∂surf (K+B) := by
    apply integral_congr_ae
    filter_upwards [ae_frontier _] with x hx
    simp only [g,gaussDirection_on_frontier ⟨0,hj⟩ hs he' hx]
  have h := summand_change hn hi hs he h₀ (supporting hb) (unique hb) hc
    (point_deriv hb) (radius_continuousAt hb) (fun u v _ => radius_tangent hb u v)
    (show (0 : ℝ) ≤ 1 by norm_num) g hgm (by simpa only [one_smul] using hgb)
  simp only [one_smul] at h
  rw [hJ,h]
  let D := fun x => |(ContinuousLinearMap.id ℝ (E n) +
    (radius B (normal K x).val).comp (shape Y x)).det|
  have hD : Integrable D (surf K) := by
    have hd := (continuous_summand_det (radius_continuousAt hb) 1).abs
    simp only [one_smul] at hd
    exact integrable_shape_test hn ⟨0,hi⟩ hs he hd
  let F := fun x => x + point B (normal K x).val
  have hF : AEMeasurable F (surf K) := by
    have hp : Continuous (fun u : U n => point B u.val) :=
      hc.continuousOn.comp_continuous continuous_subtype_val fun u => u.property
    exact aemeasurable_id.add (hp.measurable.comp_aemeasurable (ae_normal hn ⟨0,hi⟩))
  have hmap : MapsTo F (frontier (K : Set (E n))) (frontier (↑(K+B) : Set (E n))) := by
    intro x hx
    have hx' := (mem_bundle_iff.mp (bundle_add_summand
      (mem_bundle_iff.mpr (normal_spec ⟨0,hi⟩ hx)) (supporting hb _) zero_le_one)).mem_frontier
    simpa only [one_smul] using hx'
  have hr : Integrable (fun x => D x * g (F x)) (surf K) := by
    obtain ⟨b,hb'⟩ := hgb
    refine (hD.norm.mul_const b).mono'
      (hD.aestronglyMeasurable.mul (hgm.comp_aemeasurable hF).aestronglyMeasurable) ?_
    filter_upwards [ae_frontier K] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb' _ (hmap hx)) (norm_nonneg _)
  apply integral_mono_ae (integrable_curvature_value hn ⟨0,hi⟩ hs he hf v) hr
  have hg : ∀ᵐ x ∂surf K, DifferentiableAt ℝ (gauss Y) x := by
    subst K; exact gauss_ae_surf hn hs ⟨0,hi⟩
  filter_upwards [ae_frontier K,hg] with x hx hd
  have hx' := mem_bundle_iff.mpr (normal_spec ⟨0,hi⟩ hx)
  have h₁ : (normal K x,F x) ∈ bundle (K+B) := by
    simpa only [one_smul] using bundle_add_summand hx' (supporting hb _) zero_le_one
  have h₂ := (gaussDirection_on_frontier ⟨0,hj⟩ hs he' (hmap hx)).trans
    (normal_eq_of_bundle ⟨0,hj⟩ ⟨s,_,hs,he'⟩ h₁)
  have hx₀ : (normal K x,x) ∈ bundle (Y+s • unitBall n) := by rw [←he]; exact hx'
  unfold g
  rw [h₂,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (curvature_order hb hs hx₀ hd v) (hpos _)

end SmoothSummand
end Dar.Boundary
