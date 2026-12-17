module

public import Dar.SummandMap

@[expose] public section

/-!
# The area formula for addition of a smooth summand

The area multiplier of x ↦ x + t P(N(x)) is the determinant of
I + t DP(N(x)) W(x). No regularity of the inverse map is required.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal
namespace Dar.Boundary
open Competitor

variable {n : ℕ} {K B Y : ConvexBody (E n)} {x : E n} {s t : ℝ}
  {P : E n → E n} {R : E n → E n →L[ℝ] E n} {c : ℝ≥0}

theorem continuous_summand_det (hc : ∀ u : U n, ContinuousAt R u.val) (t : ℝ) :
    Continuous (fun p : U n × (E n →L[ℝ] E n) =>
      (ContinuousLinearMap.id ℝ (E n) + t • (R p.1.val).comp p.2).det) := by
  have h : Continuous (fun u : U n => R u.val) :=
    continuous_iff_continuousAt.mpr fun u => (hc u).comp continuous_subtype_val.continuousAt
  exact ContinuousLinearMap.continuous_det.comp
    (continuous_const.add ((show Continuous (fun _ : U n × (E n →L[ℝ] E n) => t) from continuous_const).smul ((h.comp continuous_fst).clm_comp continuous_snd)))

variable [NeZero n]

private theorem summand_det_bound (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) (hc : ∀ u : U n, ContinuousAt R u.val) (t : ℝ) :
    ∃ C : ℝ, ∀ x ∈ frontier (K : Set (E n)),
      ‖(ContinuousLinearMap.id ℝ (E n) + t • (R (gaussDirection Y x).val).comp (shape Y x)).det‖ ≤ C := by
  obtain ⟨A,hA⟩ := ((isCompact_univ (X := U n)).prod
    (isCompact_closedBall (0 : E n →L[ℝ] E n) s⁻¹)).exists_bound_of_continuousOn
      (E := ℝ) (f := fun p : U n × (E n →L[ℝ] E n) =>
        (ContinuousLinearMap.id ℝ (E n) + t • (R p.1.val).comp p.2).det)
      (continuous_summand_det hc t).continuousOn
  refine ⟨A,fun x hfx => hA (gaussDirection Y x,shape Y x) ⟨mem_univ _,?_⟩⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  subst K
  exact shape_bound hs (mem_bundle_iff.mpr (normal_spec ⟨0,hi⟩ hfx))

private theorem summand_det_measurable (Y : ConvexBody (E n))
    (hc : ∀ u : U n, ContinuousAt R u.val) (t : ℝ) :
    Measurable (fun x =>
      (ContinuousLinearMap.id ℝ (E n) + t • (R (gaussDirection Y x).val).comp (shape Y x)).det) :=
  by
    have h := (continuous_summand_det hc t).measurable.comp
      ((measurable_gaussDirection Y).prodMk (measurable_shape Y))
    simp only [Function.comp_def] at h
    exact h

set_option maxHeartbeats 400000 in
theorem summand_change (hn : 2 ≤ n) (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n)
    (h₀ : 0 ∈ B) (hP : ∀ u : U n, (u,P u.val) ∈ bundle B)
    (hu : ∀ u : U n, ∀ y, (u,y) ∈ bundle B → y = P u.val)
    (hl : LipschitzOnWith c P (U n)) (hd : ∀ u : U n, HasFDerivAt P (R u.val) u.val)
    (hc : ∀ u : U n, ContinuousAt R u.val)
    (htan : ∀ u : U n, ∀ v, ⟪u.val,v⟫ = 0 → ⟪u.val,R u.val v⟫ = 0)
    (ht : 0 ≤ t) (f : E n → ℝ) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ x ∈ frontier (↑(K+t • B) : Set (E n)), ‖f x‖ ≤ C) :
    (∫ x, f x ∂surf (K+t • B)) =
      ∫ x, |(ContinuousLinearMap.id ℝ (E n) + t • (R (normal K x).val).comp (shape Y x)).det| *
        f (x+t • P (normal K x).val) ∂surf K := by
  let D := fun x : E n => ContinuousLinearMap.id ℝ (E n) +
    t • (R (gaussDirection Y x).val).comp (shape Y x)
  have ga : ∀ᵐ x ∂surf K, DifferentiableAt ℝ (gauss Y) x := by
    subst K
    exact gauss_ae_surf hn hs ⟨0,hi⟩
  have hx (x : E n) (hx : x ∈ frontier (K : Set (E n))) : (normal K x,x) ∈ bundle (Y+s • unitBall n) := by
    rw [←he]; exact mem_bundle_iff.mpr (normal_spec ⟨0,hi⟩ hx)
  have h₁ : ∀ᵐ x ∂surf K, HasFDerivAt (summandMap Y P t) (D x) x := by
    filter_upwards [ga,ae_frontier K] with x hdx hfx
    exact hasFDerivAt_summandMap (by rw [coreDist_eq hs.le (hx x hfx)]; exact hs) hdx hd t
  have h₂ : ∀ᵐ x ∂surf K, ∀ v, ⟪(normal K x).val,D x v⟫ = ⟪(normal K x).val,v⟫ := by
    filter_upwards [ga,ae_frontier K] with x hdx hfx
    intro v
    change ⟪(normal K x).val,v + t • R (gaussDirection Y x).val (shape Y x v)⟫ = _
    rw [gaussDirection_on_frontier ⟨0,hi⟩ hs he hfx,inner_add_right,real_inner_smul_right]
    have ht' : ⟪(normal K x).val,shape Y x v⟫ = 0 := by
      rw [←gauss_eq hs (hx x hfx),real_inner_comm]
      exact shape_tangent (by rw [coreDist_eq hs.le (hx x hfx)]; exact hs) hdx v
    rw [htan _ _ ht',mul_zero,add_zero]
  have h₃ := summand_det_measurable Y hc t
  have h₄ := summand_det_bound hi hs he hc t
  refine (surface_change (D := D) hn hi (interior_add_summand hi h₀ t) hs he hs
    (parallel_add_summand he B t) (summandMap_lip ⟨0,hi⟩ hs he hl t)
    (summandMap_measurable Y hl t) (summandMap_bijOn hi hs he h₀ hP hu ht)
    (fun _ => summandMap_normal hi hs he h₀ hP ht) h₁ h₂ h₃ h₄ f hf hb).trans
    (integral_congr_ae ?_)
  filter_upwards [ae_frontier K] with x hfx
  simp only [D,summandMap,gaussDirection_on_frontier ⟨0,hi⟩ hs he hfx]

theorem summand_surface_change (hn : 2 ≤ n) (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n)
    (h₀ : 0 ∈ B) (hP : ∀ u : U n, (u,P u.val) ∈ bundle B)
    (hu : ∀ u : U n, ∀ y, (u,y) ∈ bundle B → y = P u.val)
    (hl : LipschitzOnWith c P (U n)) (hd : ∀ u : U n, HasFDerivAt P (R u.val) u.val)
    (hc : ∀ u : U n, ContinuousAt R u.val)
    (htan : ∀ u : U n, ∀ v, ⟪u.val,R u.val v⟫ = 0)
    (ht : 0 ≤ t) (f : U n → ℝ) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ u, ‖f u‖ ≤ C) :
    (∫ u, f u ∂areaMeasure (n-1) (K+t • B)) =
      ∫ x, |(ContinuousLinearMap.id ℝ (E n) + t • (R (normal K x).val).comp (shape Y x)).det| *
        f (normal K x) ∂surf K := by
  have hj := interior_add_summand hi h₀ t
  have he' := parallel_add_summand he B t
  let g := f ∘ gaussDirection (Y+t • B)
  have hm : Measurable g := hf.comp (measurable_gaussDirection _)
  have hbound : ∃ C : ℝ, ∀ x ∈ frontier (↑(K+t • B) : Set (E n)), ‖g x‖ ≤ C :=
    hb.imp fun _ h _ _ => h _
  rw [←area_map hn ⟨0,hj⟩,integral_map (ae_normal hn ⟨0,hj⟩) hf.aestronglyMeasurable]
  refine Eq.trans (b := ∫ x, g x ∂surf (K+t • B)) (integral_congr_ae ?_) ?_
  · filter_upwards [ae_frontier _] with x hx
    exact congrArg f (gaussDirection_on_frontier ⟨0,hj⟩ hs he' hx).symm
  refine (summand_change hn hi hs he h₀ hP hu hl hd hc
    (fun u v _ => htan u v) ht g hm hbound).trans (integral_congr_ae ?_)
  filter_upwards [ae_frontier K] with x hx
  have h := gaussDirection_on_frontier ⟨0,hj⟩ hs he'
    ((summandMap_bijOn hi hs he h₀ hP hu ht).mapsTo hx)
  rw [summandMap_normal hi hs he h₀ hP ht hx,summandMap,
    gaussDirection_on_frontier ⟨0,hi⟩ hs he hx] at h
  simp only [g,Function.comp_apply,h]

end Dar.Boundary
