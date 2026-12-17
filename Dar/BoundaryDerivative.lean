module

public import Dar.BoundaryRadial

@[expose] public section

/-!
# Volume derivative of an inward boundary variation

The contraction bound controls the loss of volume on each ray by an
integrable multiple of its original volume density. Radial integration
and the boundary area formula then convert the pointwise speed to the
first variation of volume.
-/

open MeasureTheory Metric Set Convex ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace Dar.Boundary
open Competitor

variable {n : ℕ} {K : ConvexBody (E n)} {F : U n × E n → ℝ}

private noncomputable def ray (K : ConvexBody (E n)) (u : U n) : ℝ :=
  radialFun (K : Set (E n)) u.val ^ n / n

private theorem continuous_ray (hK : (0 : E n) ∈ interior (K : Set (E n))) :
    Continuous (ray K) :=
  ((isStarBody_of_isCompact_convex K.isCompact K.convex hK).continuous_radialFun.pow n).div_const _

private theorem scalar_bound {A t a b : ℝ} (hn : 0 < n) (hp : 0 < 1 - t*A) (ht : 0 < t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : (1 - t*A) * a ≤ b) (hu : b ≤ a) :
    ‖(b^n / (n : ℝ) - a^n / n) / t‖ ≤ A * a^n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := (one_add_mul_le_pow (show -2 ≤ -(t*A) by linarith) n)
  rw [← sub_eq_add_neg] at h
  have hh := (mul_le_mul_of_nonneg_right h (pow_nonneg ha n)).trans
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg hp.le ha) hl n :
      (1-t*A)^n * a^n ≤ b^n)
  rw [Real.norm_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (div_le_div_of_nonneg_right (pow_le_pow_left₀ hb hu n) hn'.le)) ht.le),
    ← neg_div,neg_sub,← sub_div,div_le_iff₀ ht,div_le_iff₀ hn']
  linarith only [hh]

private theorem bound (hn : 0 < n) (hK : (0 : E n) ∈ interior (K : Set (E n))) (hF : Test F) :
    ∃ A : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : E n) ∈ interior (vary K F t : Set (E n)) ∧
      ∀ u : U n, ‖(ray (vary K F t) u - ray K u) / t‖ ≤
        A * radialFun (K : Set (E n)) u.val ^ n := by
  obtain ⟨A,_,h⟩ := eventually_vary hK hF
  refine ⟨A,?_⟩
  filter_upwards [h.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self),self_mem_nhdsWithin]
    with t ht ht'
  change 0 < t at ht'
  have hv := interior_subset ht.2.2.2
  have hk := interior_subset hK
  refine ⟨ht.2.2.2,fun u => ?_⟩
  have hu : u.val ≠ 0 := by
    intro he
    have hm := mem_sphere_zero_iff_norm.mp u.property
    simp [he] at hm
  apply scalar_bound hn ht.1 ht' (radialFun_nonneg _ _) (radialFun_nonneg _ _)
  · apply (smul_mem_iff_le_radialFun (vary K F t).isCompact
      ((vary K F t).convex.starConvex hv) hv hu (mul_nonneg ht.1.le (radialFun_nonneg _ _))).mp
    rw [mul_smul]
    exact ht.2.2.1 (smul_mem_smul_set (radialFun_smul_mem K.isCompact hk hu))
  · apply (smul_mem_iff_le_radialFun K.isCompact (K.convex.starConvex hk)
      hk hu (radialFun_nonneg _ _)).mp
    exact vary_subset K hF ht'.le (radialFun_smul_mem (vary K F t).isCompact hv hu)

variable [NeZero n]

private theorem volume_ray (hK : (0 : E n) ∈ interior (K : Set (E n))) :
    volume.real (K : Set (E n)) = ∫ u, ray K u ∂(volume : Measure (E n)).toSphere := by
  have star := isStarBody_of_isCompact_convex K.isCompact K.convex hK
  rw [← dualMixedVolume_finrank_eq_volumeReal star univ,dualMixedVolume_def]
  simp only [E,finrank_euclideanSpace_fin,sub_self,Real.rpow_zero,mul_one,
    Real.rpow_natCast,ray,div_eq_inv_mul,integral_const_mul]

private noncomputable def rate (K : ConvexBody (E n)) (F : U n × E n → ℝ) (u : U n) : ℝ :=
  let x := radialBoundaryMap (K : Set (E n)) u
  Neg.neg (F (normal K x,x) * (radialFun (K : Set (E n)) u.val ^ (n-1) /
    radialCosAngle (K : Set (E n)) u))

private theorem ray_deriv (hK : (0 : E n) ∈ interior (K : Set (E n))) (hF : Test F)
    {u : U n} (hd : DifferentiableAt ℝ (radialExt (K : Set (E n))) u.val) :
    Tendsto (fun t => (ray (vary K F t) u - ray K u) / t) (𝓝[>] 0) (𝓝 (rate K F u)) := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h := ((radial_deriv hK hF hd).pow n).div_const (n : ℝ)
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_sdiff_left] at h
  simp only [Pi.pow_apply,vary_zero] at h
  unfold ray rate
  convert h using 2
  · rw [slope_def_field,sub_zero,vary_zero]
  · field_simp

private theorem integral_rate (hn : 2 ≤ n) (hK : (0 : E n) ∈ interior (K : Set (E n)))
    (hF : Test F) :
    (∫ u, rate K F u ∂(volume : Measure (E n)).toSphere) = -(∫ z, F z ∂joint K) := by
  have hm : AEMeasurable (fun x => (normal K x,x)) (surf K) :=
    (ae_normal_origin hn hK).prodMk aemeasurable_id
  rw [joint,integral_map hm hF.cont.aestronglyMeasurable,surf,
    setIntegral_frontier_eq_integral_radial hn K.isCompact K.convex hK,← integral_neg]
  rfl

/-- The derivative at zero from the right equals minus the integral of
the speed against the joint measure of the normal and base point. -/
theorem hasDeriv_vary (hn : 2 ≤ n) (hK : (0 : E n) ∈ interior (K : Set (E n))) (hF : Test F) :
    HasDerivWithinAt (fun t => volume.real (vary K F t : Set (E n)))
      (-(∫ z, F z ∂joint K)) (Ici 0) 0 := by
  obtain ⟨A,h⟩ := bound (by omega) hK hF
  let σ := (volume : Measure (E n)).toSphere
  let D (t : ℝ) (u : U n) := (ray (vary K F t) u - ray K u) / t
  let B (u : U n) := A * radialFun (K : Set (E n)) u.val ^ n
  have hB : Continuous B := continuous_const.mul
    ((isStarBody_of_isCompact_convex K.isCompact K.convex hK).continuous_radialFun.pow n)
  have hD : ∀ᶠ t in 𝓝[>] 0, AEStronglyMeasurable (D t) σ := h.mono fun t ht =>
    (((continuous_ray ht.1).sub (continuous_ray hK)).div_const t).aestronglyMeasurable
  have hd : ∀ᵐ u ∂σ, Tendsto (fun t => D t u) (𝓝[>] 0) (𝓝 (rate K F u)) := by
    filter_upwards [ae_differentiableAt_radialExt_of_finiteDimensional K hK] with u hu
    exact ray_deriv hK hF hu
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_sdiff_left,← integral_rate hn hK hF]
  apply (tendsto_integral_filter_of_dominated_convergence B hD
    (h.mono fun t ht => ae_of_all _ ht.2)
    (hB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hd).congr'
  filter_upwards [h] with t ht
  unfold D
  rw [integral_div,integral_sub
    ((continuous_ray ht.1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((continuous_ray hK).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    slope_def_field,sub_zero,vary_zero,volume_ray ht.1,volume_ray hK]

end Dar.Boundary
