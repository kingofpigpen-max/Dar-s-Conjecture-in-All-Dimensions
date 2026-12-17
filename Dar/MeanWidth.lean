module

public import Dar.Competitor

@[expose] public section

/-!
# Width of a linear image

Integrate the directional width over the open Euclidean unit ball.
No normalizing constant is needed. The resulting functional is strictly
monotone for nested images, including images of deficient dimension.
-/

open MeasureTheory Set Metric Filter Topology ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar
open Competitor

variable {n r : ℕ}

/-- Width of the linear image in a direction of arbitrary length. -/
noncomputable def imageWidth (T : E n →L[ℝ] E r) (K : ConvexBody (E n)) (u : E r) : ℝ :=
  (K.map T).innerSupportFun u + (K.map T).innerSupportFun (-u)

/-- Integrated width of the image, with Lebesgue measure on the unit ball. -/
noncomputable def W (T : E n →L[ℝ] E r) (K : ConvexBody (E n)) : ℝ :=
  ∫ u in ball (0 : E r) 1, imageWidth T K u

/-- Use the support function on the closed dual unit ball and rescale
the functional continuously, also at the zero functional. -/
private theorem support_continuous (n : ℕ) :
    Continuous (fun x : ConvexBody (E n) × StrongDual ℝ (E n) => x.1.supportFun x.2) := by
  let D := StrongDual ℝ (E n)
  let c (f : D) := max ‖f‖ 1
  have hc : Continuous c := continuous_norm.max continuous_const
  have hp (f : D) : 0 < c f := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let g (f : D) : Metric.closedBall (0 : D) 1 :=
    ⟨(c f)⁻¹ • f, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hp f).le)]
      exact (inv_mul_le_iff₀ (hp f)).mpr (by rw [mul_one]; exact le_max_left _ _)⟩
  have hg : Continuous g :=
    ((hc.inv₀ (fun f => (hp f).ne')).smul continuous_id).subtype_mk _
  have hr : Continuous (fun x : ConvexBody (E n) × D => x.1.radstromEmbedding (g x.2)) :=
    (isometry_radstromEmbedding.continuous.comp continuous_fst).eval (hg.comp continuous_snd)
  apply ((hc.comp continuous_snd).mul hr).congr
  intro x
  simp only [Pi.mul_apply, Function.comp_apply, radstromEmbedding_apply]
  change c x.2 * x.1.supportFun ((c x.2)⁻¹ • x.2) = x.1.supportFun x.2
  rw [supportFun_smul_of_nonneg _ _ (inv_nonneg.mpr (hp _).le), mul_inv_cancel_left₀ (hp _).ne']

theorem continuous_imageWidth (n r : ℕ) :
    Continuous (fun x : ((E n →L[ℝ] E r) × ConvexBody (E n)) × E r =>
      imageWidth x.1.1 x.1.2 x.2) := by
  let A := (E n →L[ℝ] E r) × ConvexBody (E n)
  have hf (f : A × E r → E r) (hc : Continuous f) :
      Continuous (fun x : A × E r => (x.1.2.map x.1.1).innerSupportFun (f x)) := by
    simp_rw [innerSupportFun_eq_supportFun_toDual, supportFun_map]
    exact (support_continuous n).comp ((continuous_snd.comp continuous_fst).prodMk
      (((InnerProductSpace.toDual ℝ (E r)).continuous.comp hc).clm_comp
        (continuous_fst.comp continuous_fst)))
  exact (hf _ continuous_snd).add (hf _ continuous_snd.neg)

theorem continuous_W (n r : ℕ) :
    Continuous (fun x : (E n →L[ℝ] E r) × ConvexBody (E n) => W x.1 x.2) := by
  have ht := continuous_parametric_integral_of_continuous
    (f := fun x : (E n →L[ℝ] E r) × ConvexBody (E n) => imageWidth x.1 x.2)
    (μ := volume.restrict (ball (0 : E r) 1)) (continuous_imageWidth n r)
    (isCompact_closedBall 0 1)
  simp only [Measure.restrict_restrict measurableSet_closedBall,
    inter_eq_self_of_subset_right ball_subset_closedBall] at ht
  exact ht

variable (T : E n →L[ℝ] E r) (K : ConvexBody (E n))

theorem imageWidth_continuous : Continuous (imageWidth T K) :=
  (continuous_imageWidth n r).comp ((continuous_const (y := (T,K))).prodMk continuous_id)

theorem imageWidth_integrable : IntegrableOn (imageWidth T K) (ball (0 : E r) 1) volume :=
  ((imageWidth_continuous T K).continuousOn.integrableOn_compact
    (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall


theorem W_nonneg : 0 ≤ W T K := by
  apply integral_nonneg
  intro u
  simpa [imageWidth] using (K.map T).innerSupportFun_add_le u (-u)

theorem W_vadd (v : E n) : W T (v +ᵥ K) = W T K := by
  have he : (v +ᵥ K).map T = T v +ᵥ K.map T := by
    apply ConvexBody.ext
    rw [coe_map, coe_vadd, coe_vadd, coe_map, image_vadd_distrib]
  unfold W
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  unfold imageWidth
  rw [he, innerSupportFun_vadd, innerSupportFun_vadd, inner_neg_right]
  ring

theorem W_neg : W (-T) K = W T K := by
  unfold W
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  simp only [imageWidth, innerSupportFun_eq_supportFun_toDual, supportFun_map,
    ContinuousLinearMap.comp_neg, map_neg, ContinuousLinearMap.neg_comp, neg_neg]
  exact add_comm _ _

theorem W_smul_of_nonneg {a : ℝ} (ha : 0 ≤ a) : W (a • T) K = a * W T K := by
  unfold W
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  simp only [imageWidth, innerSupportFun_eq_supportFun_toDual, supportFun_map,
    ContinuousLinearMap.comp_smul, supportFun_smul_of_nonneg _ _ ha, mul_add]

theorem W_smul (a : ℝ) : W (a • T) K = |a| * W T K := by
  rcases le_total 0 a with hp | hn
  · rw [abs_of_nonneg hp, W_smul_of_nonneg T K hp]
  · have hn' : (-a) • T = -(a • T) := neg_smul a T
    rw [abs_of_nonpos hn, ← W_smul_of_nonneg T K (neg_nonneg.mpr hn), hn', W_neg]

variable {K L : ConvexBody (E n)}

private theorem support_le_of_image_subset
    (h : T '' (K : Set (E n)) ⊆ T '' (L : Set (E n))) (u : E r) :
    (K.map T).innerSupportFun u ≤ (L.map T).innerSupportFun u :=
  innerSupportFun_le_iff.mpr fun x hx => inner_le_innerSupportFun u
    (show x ∈ (↑(L.map T) : Set (E r)) by
      rw [coe_map]
      exact h ((coe_map T K).subset hx))

theorem W_mono_image (h : T '' (K : Set (E n)) ⊆ T '' (L : Set (E n))) :
    W T K ≤ W T L :=
  integral_mono (imageWidth_integrable T K) (imageWidth_integrable T L) fun u =>
    add_le_add (support_le_of_image_subset T h u) (support_le_of_image_subset T h (-u))

theorem W_mono (h : K ≤ L) : W T K ≤ W T L :=
  W_mono_image T (image_mono h)

/-- Equality of the integrals on nested images implies equality of the
directional widths on the whole unit sphere, hence of the supports. -/
theorem W_strict_image (h : T '' (K : Set (E n)) ⊆ T '' (L : Set (E n)))
    (hne : T '' (K : Set (E n)) ≠ T '' (L : Set (E n))) : W T K < W T L := by
  refine lt_of_le_of_ne (W_mono_image T h) fun he => hne ?_
  have hae : imageWidth T K =ᵐ[volume.restrict (ball 0 1)] imageWidth T L :=
    (integral_eq_iff_of_ae_le (imageWidth_integrable T K) (imageWidth_integrable T L)
      (Eventually.of_forall fun u =>
        add_le_add (support_le_of_image_subset T h u) (support_le_of_image_subset T h (-u)))).mp he
  have hc := imageWidth_continuous T K
  have hd := imageWidth_continuous T L
  have ha := Measure.eqOn_of_ae_eq hae hc.continuousOn hd.continuousOn
    (by rw [isOpen_ball.interior_eq]; exact subset_closure)
  have hb := ha.closure hc hd
  rw [closure_ball _ one_ne_zero] at hb
  rw [← coe_map, ← coe_map, ← ConvexBody.ext_iff]
  have hab : K.map T ≤ L.map T := by
    change (↑(K.map T) : Set (E r)) ⊆ ↑(L.map T)
    rw [coe_map, coe_map]
    exact h
  apply le_antisymm hab
  apply le_iff_forall_innerSupportFun_sphere_le.mpr
  intro u
  have hu := hb (sphere_subset_closedBall u.property)
  unfold imageWidth at hu
  linarith only [hu, support_le_of_image_subset T h (-u.val)]

theorem W_strict (h : K ≤ L) (hne : T '' (K : Set (E n)) ≠ T '' (L : Set (E n))) :
    W T K < W T L :=
  W_strict_image T (image_mono h) hne


/-- A nonzero operator cannot be constant on an open ball. -/
theorem W_pos (hT : T ≠ 0) (hK : (interior (K : Set (E n))).Nonempty) : 0 < W T K := by
  obtain ⟨a, ha⟩ := hK
  have hsub : ConvexBody.singleton a ≤ K := by
    intro x hx
    rw [ConvexBody.mem_singleton.mp hx]
    exact interior_subset ha
  refine (W_nonneg T _).trans_lt (W_strict T hsub ?_)
  intro he
  rw [ConvexBody.coe_singleton, image_singleton] at he
  apply hT
  apply ContinuousLinearMap.ext
  intro x
  have hc : ContinuousAt (fun t : ℝ => a + t • x) 0 := by fun_prop
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), a + t • x ∈ (K : Set (E n)) :=
    hc.eventually (by simpa using
      (show ∀ᶠ y in 𝓝 a, y ∈ (K : Set (E n)) from mem_interior_iff_mem_nhds.mp ha))
  obtain ⟨t, ht, hx⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
    (hm.filter_mono nhdsWithin_le_nhds)).exists
  have ht' : T (a + t • x) = T a := he.symm.subset (mem_image_of_mem T hx)
  rw [map_add, map_smul, add_eq_left] at ht'
  exact (smul_eq_zero.mp ht').resolve_left ht.ne'

/-- Uniform comparison with the operator norm for a fixed body with
nonempty interior. The sphere may be empty in dimension zero. -/
theorem W_coercive_body (r : ℕ) (K : ConvexBody (E n))
    (hK : (interior (K : Set (E n))).Nonempty) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : E n →L[ℝ] E r, c * ‖S‖ ≤ W S K := by
  let D := E n →L[ℝ] E r
  have hn (S : D) (hs : S ≠ 0) : ‖S‖⁻¹ • S ∈ sphere (0 : D) 1 := by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hs)]
  by_cases hne : (sphere (0 : D) 1).Nonempty
  · have hc : Continuous (fun S : D => W S K) :=
      (continuous_W n r).comp (continuous_id.prodMk (continuous_const (y := K)))
    obtain ⟨S,hs,hmin⟩ := (isCompact_sphere (0 : D) 1).exists_isMinOn hne hc.continuousOn
    have hs' : S ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hs]; norm_num)
    refine ⟨W S K, W_pos S hs' hK, ?_⟩
    intro R
    by_cases hr : R = 0
    · simpa [hr] using W_nonneg R K
    have hl : W S K ≤ W (‖R‖⁻¹ • R) K := hmin (hn R hr)
    rw [W_smul_of_nonneg R K (by positivity : 0 ≤ ‖R‖⁻¹), le_inv_mul_iff₀ (norm_pos_iff.mpr hr)] at hl
    exact (mul_comm _ _).le.trans hl
  · refine ⟨1, one_pos, ?_⟩
    intro S
    have hz : S = 0 := by_contra fun h => hne ⟨_, hn S h⟩
    simpa [hz] using W_nonneg S K

theorem W_coercive (n r : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : E n →L[ℝ] E r) (K : ConvexBody (E n)),
      unitBall n ≤ K → c * ‖S‖ ≤ W S K := by
  obtain ⟨c, hc, hle⟩ := W_coercive_body r (unitBall n) ⟨0,zero_mem_interior_unitBall _⟩
  exact ⟨c,hc,fun S _ h => (hle S).trans (W_mono S h)⟩

end Dar
