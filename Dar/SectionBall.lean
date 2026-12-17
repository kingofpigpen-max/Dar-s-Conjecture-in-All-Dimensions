module

public import Dar.SectionShape

@[expose] public section

/-!
# Parallel bodies in the sections

For a ball perturbation the radius operator is a scalar multiple of
the tangent projection. Since the compressed shape already has tangent
range, its Jacobian is the usual characteristic polynomial.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal

namespace Dar.Boundary.Chart.Frame
open Competitor ContinuousLinearMap Ellipsoid

variable {n j : ℕ} {F : Frame n j} {K Y : ConvexBody (E n)}
  {s δ t : ℝ} {A : Set (U n)} {D : Set F.Vᗮ}

theorem ball_body (t : ℝ) :
    Ellipsoid.body (t • ContinuousLinearMap.id ℝ (E j)) = t • unitBall j := by
  apply SetLike.coe_injective
  rw [Ellipsoid.body,map_smulₛₗ,conj_trivial,adjoint_id,coe_map,coe_smul]
  rfl

theorem ball_radius (ht : 0 < t) (v : U j) (x : E j) :
    Ellipsoid.radius (t • ContinuousLinearMap.id ℝ (E j)) v.val x =
      t • unitDeriv v.val x := by
  rw [Ellipsoid.radius,map_smulₛₗ,conj_trivial,adjoint_id,comp_apply,comp_apply]
  simp only [smul_apply,id_apply,unitDeriv_scale ht,map_smul,inv_smul_smul₀ ht.ne']

theorem ball_factor (ht : 0 < t) (F : Frame n j) (u : U n) {W : E n →L[ℝ] E n}
    (hw : W.IsPositive) :
    |LinearMap.det (1 +
      (Ellipsoid.radius (t • ContinuousLinearMap.id ℝ (E j)) (F.direction u).val).toLinearMap ∘ₗ
        (F.sectionShape u W).toLinearMap)| =
    LinearMap.det (1 + t • (F.sectionShape u W).toLinearMap) := by
  have hp := (F.sectionShape_pos u hw).toLinearMap
  have he : (Ellipsoid.radius (t • ContinuousLinearMap.id ℝ (E j)) (F.direction u).val).toLinearMap
      ∘ₗ (F.sectionShape u W).toLinearMap = t • (F.sectionShape u W).toLinearMap := by
    apply LinearMap.ext
    intro x
    change Ellipsoid.radius _ _ (F.sectionShape u W x) = t • F.sectionShape u W x
    rw [ball_radius ht,unitProj_fixed]
    change ⟪(F.direction u).val,(F.sectionShape u W).toLinearMap x⟫ = 0
    rw [← hp.isSymmetric,coe_coe,sectionShape_zero,inner_zero_left]
  rw [he,abs_of_pos (Wedge.positive_det hp ht.le)]

variable [NeZero n] [NeZero j]

theorem measurable_flat_mass (F : Frame n j) (hj : 2 ≤ j)
    (hi : (interior (K : Set (E n))).Nonempty) (hs : 0 < s) (hk : K = Y+s • unitBall n)
    {Z : ConvexBody (E j)} (hz : (0 : E j) ∈ Z)
    (ha : MeasurableSet A) (he : ∀ u ∈ A, 0 < ⟪u.val,F.axis.val⟫)
    (hd : InjOn F.direction A) :
    Measurable fun q : F.Vᗮ => mass (F.body K q + Z) F.vertical (F.represented K A q) := by
  have hk' : K + F.flat Z = (Y + F.flat Z) + s • unitBall n := by rw [hk,add_right_comm]
  have hi' : (interior (↑(K + F.flat Z) : Set (E n))).Nonempty := by
    apply hi.mono (interior_mono _)
    intro x hx
    rw [coe_add]
    exact ⟨x,hx,_,mem_flat.mpr ⟨0,hz,rfl⟩,by simp⟩
  convert F.measurable_section_mass hj hi' hs hk' ha he hd using 1
  funext q
  rw [represented_add_flat he]
  by_cases hq : F.Active K q
  · rw [hq.body_add_flat]
  have h₀ : F.represented K A q = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro _ ⟨u,⟨hu,y,hy⟩,rfl⟩
    exact hq (active_of_bundle hs hk hy (F.direction_pos (he u hu)).1)
  simp [h₀,mass]

theorem measurable_ball_mass (F : Frame n j) (hj : 2 ≤ j)
    (hi : (interior (K : Set (E n))).Nonempty) (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (_ht : 0 ≤ t) (ha : MeasurableSet A) (he : ∀ u ∈ A, 0 < ⟪u.val,F.axis.val⟫)
    (hd : InjOn F.direction A) :
    Measurable fun q : F.Vᗮ => mass (F.body K q + t • unitBall j) F.vertical (F.represented K A q) := by
  apply F.measurable_flat_mass hj hi hs hk _ ha he hd
  rw [← ball_body]
  exact Ellipsoid.zero_mem _

theorem ball_disintegrate (hn : 2 ≤ n) (hj : 2 ≤ j)
    (hi : (interior (K : Set (E n))).Nonempty) (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (ht : 0 ≤ t) (ha : MeasurableSet A) (hm : MeasurableSet D)
    (he : ∀ u ∈ A, δ ≤ ⟪u.val,F.axis.val⟫) (hδ : 0 < δ) (hd : InjOn F.direction A) :
    (∫⁻ x in patch K A ∩ F.index ⁻¹' D,
      ENNReal.ofReal ⟪(normal K x).val,F.axis.val⟫ *
      ENNReal.ofReal (LinearMap.det (1 + t •
        (F.sectionShape (normal K x) (shape Y x)).toLinearMap)) ∂surf K) =
    ∫⁻ q in D, mass (F.body K q + t • unitBall j) F.vertical (F.represented K A q) := by
  have hr : Regular K := hk.symm ▸ regular_parallel Y hs
  have hS := (hr.measurable_patch hi ha).inter (hm.preimage F.index.continuous.measurable)
  rcases ht.eq_or_lt with rfl | ht
  · have h₀ (B : ConvexBody (E j)) : B + (0 : ℝ) • unitBall j = B := by
      apply SetLike.coe_injective
      rw [coe_add,coe_smul,zero_smul_set (unitBall j).nonempty,add_zero]
    simp only [zero_smul,add_zero,map_one,ENNReal.ofReal_one,mul_one,h₀]
    rw [← F.disintegrate_index hn hj hi hs hk ha (fun u hu => hδ.trans_le (he u hu)) hd hm]
    symm
    let := surf_finite hn hi
    have hg := (show Continuous (fun u : U n => ⟪u.val,F.axis.val⟫) by fun_prop).measurable
    have hu : Integrable (fun x => ⟪(normal K x).val,F.axis.val⟫) (surf K) := by
      apply Integrable.of_bound (hg.comp_aemeasurable (ae_normal hn hi)).aestronglyMeasurable 1
      filter_upwards with x
      simpa [mem_sphere_zero_iff_norm.mp (normal K x).property,mem_sphere_zero_iff_norm.mp F.axis.property]
        using norm_inner_le_norm (𝕜 := ℝ) (normal K x).val F.axis.val
    apply ofReal_integral_eq_lintegral_ofReal hu.integrableOn
    filter_upwards [ae_restrict_mem hS] with x hx
    obtain ⟨u,hu,hx⟩ := hx.1
    change 0 ≤ ⟪(normal K x).val,F.axis.val⟫
    rw [hr.normal_eq hi hx]
    exact hδ.le.trans (he u hu)
  have h : Function.Injective (t • ContinuousLinearMap.id ℝ (E j)) :=
    smul_right_injective (E j) ht.ne'
  rw [← ball_body,← section_disintegrate hn hj hi hs hk h ha hm he hδ hd]
  have hdiff : ∀ᵐ x ∂surf K, DifferentiableAt ℝ (gauss Y) x := by
    rw [hk] at hi ⊢
    exact gauss_ae_surf hn hs hi
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hS,ae_restrict_of_ae hdiff] with x hx hd'
  obtain ⟨u,hu,hx⟩ := hx.1
  have hx' : 0 < coreDist Y x := by
    rw [hk] at hx
    rw [coreDist_eq hs.le hx]
    exact hs
  rw [ball_factor ht F _ (shape_positive hx' hd')]

end Dar.Boundary.Chart.Frame
