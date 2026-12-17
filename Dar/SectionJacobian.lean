module

public import Dar.SectionConcavity

@[expose] public section

/-!
# The Jacobian along the normal bundle

Disintegration takes place on the normal bundle with coordinates
consisting of the normal and the transverse section index. The
Jacobian of the perturbed projection is bounded on each chart by
the lower bound on the vertical component and the rolling radius.
-/

open Set ConvexBody Filter Topology MeasureTheory Metric
open scoped Pointwise RealInnerProductSpace NNReal ENNReal
namespace Dar.Boundary.Chart.Frame
open Competitor ContinuousLinearMap

variable {n j : ℕ} {F : Frame n j} {K Y : ConvexBody (E n)}
  {s t δ : ℝ} {A : Set (U n)}

theorem vertical_bound (F : Frame n j) (u : U n) : ⟪u.val,F.axis.val⟫ ≤ ‖F.part u.val‖ := by
  change ⟪u.val,F.lift F.vertical.val⟫ ≤ _
  rw [← part_inner]
  simpa [mem_sphere_zero_iff_norm.mp F.vertical.property] using real_inner_le_norm
    (F.part u.val) F.vertical.val

noncomputable def compressed (F : Frame n j) (v : U j) (W : E n →L[ℝ] E n) :=
  let P := F.lift.toContinuousLinearMap.comp (Ellipsoid.unitDeriv v.val)
  (adjoint P).comp (W.comp P)

theorem continuous_compressed (F : Frame n j) :
    Continuous fun z : U j × (E n →L[ℝ] E n) => F.compressed z.1 z.2 := by
  have h : Continuous (fun v : U j => Ellipsoid.unitDeriv v.val) := by
    have h₂ : Continuous (fun v : U j => Ellipsoid.radius (ContinuousLinearMap.id ℝ (E j)) v.val) :=
      continuous_iff_continuousAt.mpr fun v => by
        have hc := Ellipsoid.radius_continuousAt (T := ContinuousLinearMap.id ℝ (E j))
          (x := v.val) (ne_zero_of_mem_unit_sphere v)
        exact hc.comp (f := Subtype.val) continuous_subtype_val.continuousAt
    simpa only [Ellipsoid.radius,adjoint_id,comp_id,id_comp,id_apply] using h₂
  let P := fun z : U j × (E n →L[ℝ] E n) =>
    F.lift.toContinuousLinearMap.comp (Ellipsoid.unitDeriv z.1.val)
  have hp : Continuous P := continuous_const.clm_comp (h.comp continuous_fst)
  exact ((adjoint : (E j →L[ℝ] E n) ≃ₗᵢ⋆[ℝ] _).continuous.comp hp).clm_comp
    (continuous_snd.clm_comp hp)

noncomputable def determinant (F : Frame n j) (Y : ConvexBody (E n)) (t : ℝ)
    (z : U n × E n) : ℝ :=
  LinearMap.det (1 + t • (F.sectionShape z.1 (shape Y z.2)).toLinearMap)

noncomputable def jacobian (F : Frame n j) (Y : ConvexBody (E n)) (t : ℝ) (z : U n × E n) :=
  ENNReal.ofReal ⟪z.1.val,F.axis.val⟫ * ENNReal.ofReal (F.determinant Y t z)

noncomputable def mark (F : Frame n j) (z : U n × E n) : U n × F.Vᗮ := (z.1,F.index z.2)

theorem measurable_mark (F : Frame n j) : Measurable F.mark :=
  measurable_fst.prodMk (F.index.continuous.measurable.comp measurable_snd)

theorem measurable_determinant (F : Frame n j) (Y : ConvexBody (E n)) (t : ℝ) :
    Measurable (F.determinant Y t) := by
  have h₁ := F.continuous_compressed.measurable.comp
    ((F.measurable_direction.comp (measurable_fst (β := E n))).prodMk
      ((measurable_shape Y).comp measurable_snd))
  have h₂ : Measurable (fun z : U n × E n => ‖F.part z.1.val‖⁻¹) := by fun_prop
  exact ContinuousLinearMap.continuous_det.measurable.comp
    ((measurable_const (a := ContinuousLinearMap.id ℝ (E j))).add
      ((measurable_const (a := t)).smul (h₂.smul h₁)))

theorem measurable_jacobian (F : Frame n j) (Y : ConvexBody (E n)) (t : ℝ) :
    Measurable (F.jacobian Y t) :=
  (show Continuous (fun z : U n × E n => ⟪z.1.val,F.axis.val⟫) by fun_prop).measurable.ennreal_ofReal.mul
    (F.measurable_determinant Y t).ennreal_ofReal

set_option maxHeartbeats 500000 in
theorem jacobian_bound (F : Frame n j) (Y : ConvexBody (E n)) (t : ℝ) (hs : 0 < s)
    (hδ : 0 < δ) :
    ∃ b : ℝ, ∀ z ∈ bundle (Y+s • unitBall n), δ ≤ ⟪z.1.val,F.axis.val⟫ →
      F.jacobian Y t z ≤ ENNReal.ofReal b := by
  let B : Set (U j × (E n →L[ℝ] E n)) := univ ×ˢ Metric.closedBall (0 : E n →L[ℝ] E n) s⁻¹
  let f := fun z : ℝ × U j × (E n →L[ℝ] E n) =>
    (ContinuousLinearMap.id ℝ (E j) + t • z.1 • F.compressed z.2.1 z.2.2).det
  have hc : IsCompact B := isCompact_univ.prod (isCompact_closedBall _ _)
  have hf : Continuous f := ContinuousLinearMap.continuous_det.comp
    (continuous_const.add ((continuous_const (y := t)).smul
      ((show Continuous (fun z : ℝ × U j × (E n →L[ℝ] E n) => z.1) by fun_prop).smul
        (F.continuous_compressed.comp continuous_snd))))
  obtain ⟨b,hb⟩ := ((isCompact_Icc (a := 0) (b := δ⁻¹)).prod hc).exists_bound_of_continuousOn
    (f := f) hf.continuousOn
  refine ⟨b,fun z hz hu => ?_⟩
  have hx : ‖F.part z.1.val‖⁻¹ ∈ Icc 0 δ⁻¹ :=
    ⟨by positivity,by simpa only [one_div] using one_div_le_one_div_of_le hδ (hu.trans (F.vertical_bound z.1))⟩
  have hy : (F.direction z.1,shape Y z.2) ∈ B :=
    ⟨mem_univ _,by simp only [Metric.mem_closedBall,dist_zero_right]; exact shape_bound hs (u := z.1) hz⟩
  have h₁ : F.determinant Y t z ≤ b :=
    (le_abs_self _).trans (hb (‖F.part z.1.val‖⁻¹,F.direction z.1,shape Y z.2) ⟨hx,hy⟩)
  have h₂ : ⟪z.1.val,F.axis.val⟫ ≤ 1 := by
    simpa [mem_sphere_zero_iff_norm.mp z.1.property,mem_sphere_zero_iff_norm.mp F.axis.property]
      using real_inner_le_norm z.1.val F.axis.val
  unfold jacobian
  simpa using mul_le_mul' (ENNReal.ofReal_le_ofReal h₂) (ENNReal.ofReal_le_ofReal h₁)

end Dar.Boundary.Chart.Frame
