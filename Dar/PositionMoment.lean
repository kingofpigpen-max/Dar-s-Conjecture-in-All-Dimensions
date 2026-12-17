module

public import Dar.BoundaryRegular
public import Dar.PositionReflection

@[expose] public section

/-!
# First moments on a moving boundary

Integrating an affine function against boundary area is continuous
under Hausdorff convergence at every body with interior. Reflection
removes the odd part of the integral.
-/

open MeasureTheory Set Metric ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace Dar.Boundary
open Competitor Perturbed

variable {n : ℕ} {K L C : ConvexBody (E n)}

noncomputable def moment (K : ConvexBody (E n)) (v : E n) (M : ℝ) : ℝ :=
  ∫ x, M + ⟪v,x⟫ ∂surf K

theorem moment_vadd (K : ConvexBody (E n)) (z v : E n) (M : ℝ) :
    moment (z +ᵥ K) v M = moment K v (M + ⟪v,z⟫) := by
  have hp := surf_shift K z
  unfold moment
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable
    (show Continuous (fun x => M + ⟪v,x⟫) by fun_prop).aestronglyMeasurable]
  simp only [inner_add_right,add_assoc]

theorem moment_limit (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    {X : ℕ → ConvexBody (E n)} (hx : Tendsto X atTop (𝓝 K)) (v : E n) (M : ℝ) :
    Tendsto (fun i => moment (X i) v M) atTop (𝓝 (moment K v M)) := by
  obtain ⟨z,hz⟩ := hi
  have hi' : (0 : E n) ∈ interior (↑(-z +ᵥ K) : Set (E n)) := by
    rw [coe_vadd,interior_vadd]
    exact ⟨z,hz,neg_add_cancel z⟩
  have h := Convex.tendsto_setIntegral_frontier_const_fun hn hi'
    (WidthFrame.translate_tendsto hx (-z))
    (show Continuous (fun x => M + ⟪v,z⟫ + ⟪v,x⟫) by fun_prop)
  change Tendsto (fun i => moment (-z +ᵥ X i) v (M + ⟪v,z⟫)) atTop
    (𝓝 (moment (-z +ᵥ K) v (M + ⟪v,z⟫))) at h
  simpa only [moment_vadd,inner_neg_right,add_neg_cancel_right] using h

private theorem reflection_preserves (S : Submodule ℝ (E n))
    (hs : ∀ x ∈ K, S.reflection x ∈ K) :
    MeasurePreserving S.reflection (surf K) (surf K) := by
  let e := S.reflection.toIsometryEquiv
  have he : e ⁻¹' (K : Set (E n)) = K := by
    ext x
    constructor
    · intro hx
      change x ∈ K
      simpa only [Submodule.reflection_reflection] using hs (S.reflection x) hx
    · exact hs x
  have ht : e ⁻¹' frontier (K : Set (E n)) = frontier (K : Set (E n)) :=
    (e.toHomeomorph.preimage_frontier _).trans (congrArg frontier he)
  have h := (e.measurePreserving_euclideanHausdorffMeasure (n-1)).restrict_preimage
    (isClosed_frontier (s := (K : Set (E n)))).measurableSet
  rwa [ht] at h

variable [NeZero n]

theorem moment_reflected (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    {S : Submodule ℝ (E n)} (hs : ∀ x ∈ K, S.reflection x ∈ K)
    {v : E n} (hv : S.reflection v = -v) (M : ℝ) :
    moment K v M = (areaMeasure (n-1) K).real univ * M := by
  have := surf_finite hn hi
  have hp := reflection_preserves S hs
  have hf : Continuous (fun x : E n => ⟪v,x⟫) := by fun_prop
  have he : (∫ x, ⟪v,x⟫ ∂surf K) = 0 := by
    have ht : (∫ x, ⟪v,x⟫ ∂surf K) = ∫ x, ⟪v,S.reflection x⟫ ∂surf K := by
      conv_lhs => rw [← hp.map_eq]
      exact integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable
    have hh (x : E n) : ⟪v,S.reflection x⟫ = -⟪v,x⟫ := by
      conv_lhs => lhs; rw [← Submodule.reflection_reflection S v]
      rw [S.reflection.inner_map_map,hv,inner_neg_left]
    simp_rw [hh] at ht
    rw [integral_neg] at ht
    linarith
  have hint : Integrable (fun x => ⟪v,x⟫) (surf K) := by
    have he : (surf K).restrict (K : Set (E n)) = surf K := by
      apply Measure.restrict_eq_self_of_ae_mem
      filter_upwards [ae_frontier K] with x hx
      exact (normal_spec hi hx).mem
    rw [← he]
    exact hf.continuousOn.integrableOn_compact K.isCompact
  rw [moment,integral_add (integrable_const M) hint,he,add_zero,integral_const,smul_eq_mul,
      ← area_map hn hi,measureReal_def,measureReal_def,
      Measure.map_apply_of_aemeasurable (ae_normal hn hi) MeasurableSet.univ,preimage_univ]

theorem moment_joint (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    (x v : E n) (M : ℝ) :
    (∫ z, M + ⟪v,x+z.2⟫ ∂joint K) = moment (x +ᵥ K) v M := by
  have hc : Continuous (fun z : U n × E n => M + ⟪v,x+z.2⟫) := by fun_prop
  rw [joint,integral_map (ae_pair hn hi) hc.aestronglyMeasurable,moment_vadd,moment]
  simp only [inner_add_right,add_assoc]

end Dar.Boundary
