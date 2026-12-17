module

public import Dar.Rolling
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

@[expose] public section

/-!
# Subgradients of the squared support function

The subgradient at a nonzero vector is the corresponding exposed
face dilated by the value of the support function.
-/

open MeasureTheory Set Metric ConvexBody Convex TauCeti Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal
namespace Dar.Rolling
open Competitor

variable {n : ℕ} {K : ConvexBody (E n)}

noncomputable def MA (K : ConvexBody (E n)) : Measure (E n) :=
  mongeAmpereMeasure volume (fun x => (F K x : EReal))

noncomputable def faceImage (K : ConvexBody (E n)) (s : Set (E n)) : Set (E n) :=
  subgradientImage (innerₗ (E n)) (fun x => (F K x : EReal)) s

theorem potential_convex (hK : (0 : E n) ∈ interior (K : Set (E n))) :
    ConvexOn ℝ univ (F K) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have h := K.innerSupportFun_add_le (a • x) (b • y)
  rw [K.innerSupportFun_smul_of_nonneg _ ha, K.innerSupportFun_smul_of_nonneg _ hb] at h
  have h0 : 0 ≤ K.innerSupportFun (a • x + b • y) := by
    simpa using K.inner_le_innerSupportFun (a • x + b • y) (show (0 : E n) ∈ K from
      interior_subset hK)
  simp only [F, smul_eq_mul]
  apply le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 h 2) (by norm_num : (0:ℝ) ≤ 2))
  have h₁ := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (K.innerSupportFun x - K.innerSupportFun y))
  linear_combination h₁ / 2 +
    (a * K.innerSupportFun x ^ 2 + b * K.innerSupportFun y ^ 2) / 2 * hab

theorem MA_apply (hK : (0 : E n) ∈ interior (K : Set (E n))) {s : Set (E n)}
    (hs : MeasurableSet s) : MA K s = volume (faceImage K s) := by
  have hh : Convex ℝ {p : E n × ℝ | (F K p.1 : EReal) ≤ (p.2 : EReal)} := by
    simpa using (potential_convex hK).convex_epigraph
  unfold MA faceImage
  rw [mongeAmpereMeasure_apply volume hh (fun _ => EReal.coe_ne_bot _)
    (Measure.AbsolutelyContinuous.rfl (μ := volume)) hs]
  simp

private theorem sub_iff {x y : E n} :
    y ∈ subdifferential (innerₗ (E n)) (fun z => (F K z : EReal)) x ↔
    ∀ z, F K x + (⟪z, y⟫ - ⟪x, y⟫) ≤ F K z := by
  rw [mem_subdifferential_iff_forall_toReal_add_le _ (fun _ => EReal.coe_ne_bot _)
    (EReal.coe_ne_top _)]
  simp only [EReal.coe_ne_top, ne_eq, not_false_eq_true, forall_true_left, EReal.toReal_coe]
  change (∀ z, F K x + ⟪z - x,y⟫ ≤ F K z) ↔ _
  simp only [inner_sub_left]

private theorem support_critical {x y : E n}
    (hp : 0 < K.innerSupportFun x)
    (hy : ∀ z, F K x + (⟪z, y⟫ - ⟪x, y⟫) ≤ F K z) :
    ⟪x,y⟫ = K.innerSupportFun x ^ 2 := by
  have h0 := hy 0
  simp only [F, inner_zero_left, innerSupportFun_zero] at h0
  have hxy : 0 ≤ ⟪x,y⟫ := by nlinarith
  have hp2 := sq_pos_of_pos hp
  have h := hy ((⟪x,y⟫ / K.innerSupportFun x ^ 2) • x)
  simp only [F, real_inner_smul_left,
    K.innerSupportFun_smul_of_nonneg _ (div_nonneg hxy hp2.le)] at h
  field_simp at h
  nlinarith [sq_nonneg (⟪x,y⟫ - K.innerSupportFun x ^ 2)]

theorem sub_face (hK : (0 : E n) ∈ interior (K : Set (E n))) {x y : E n} (hx : x ≠ 0) :
    y ∈ subdifferential (innerₗ (E n)) (fun z => (F K z : EReal)) x ↔
      ∃ p ∈ K, ⟪p,x⟫ = K.innerSupportFun x ∧ y = K.innerSupportFun x • p := by
  have hp := (innerSupportFun_pos_iff hK).mpr hx
  rw [sub_iff]
  constructor
  · intro hy
    have hc := support_critical hp hy
    refine ⟨(K.innerSupportFun x)⁻¹ • y, ?_, ?_, (smul_inv_smul₀ hp.ne' y).symm⟩
    · rw [← SetLike.mem_coe, ← wulffShape_innerSupportFun_eq K, mem_wulffShape_iff]
      intro u
      have hu := support_pos hK u
      have h := hy ((K.innerSupportFun x / K.innerSupportFun u.val) • u.val)
      simp only [F, hc, real_inner_smul_left, K.innerSupportFun_smul_of_nonneg _
        (div_pos hp hu).le, div_mul_cancel₀ _ hu.ne'] at h
      rw [real_inner_smul_left,real_inner_comm _ y,inv_mul_le_iff₀ hp]
      field_simp at h
      nlinarith
    · rw [real_inner_smul_left,real_inner_comm _ y,hc]
      field_simp
  · rintro ⟨p,hpK,hpx,rfl⟩ z
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm p x,hpx,real_inner_comm p z]
    unfold F
    nlinarith [mul_le_mul_of_nonneg_left (K.inner_le_innerSupportFun z hpK) hp.le,
      sq_nonneg (K.innerSupportFun z - K.innerSupportFun x)]


theorem MA_zero [Nonempty (Fin n)] (hK : (0 : E n) ∈ interior (K : Set (E n))) :
    MA K {0} = 0 := by
  rw [MA_apply hK (measurableSet_singleton _)]
  apply measure_mono_null (t := {(0 : E n)}) _ (measure_singleton _)
  intro y hy
  rw [faceImage, subgradientImage_singleton, sub_iff] at hy
  change y = 0
  by_contra h
  have hp := (innerSupportFun_pos_iff hK).mpr h
  have hn := norm_pos_iff.mpr h
  have hh := hy ((‖y‖ ^ 2 / K.innerSupportFun y ^ 2) • y)
  simp only [F, innerSupportFun_zero, inner_zero_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, K.innerSupportFun_smul_of_nonneg _
      (div_nonneg (sq_nonneg _) (sq_nonneg _))] at hh
  field_simp at hh
  nlinarith [pow_pos hn 4]

private theorem face_scaled {r : ℝ} (hr : 0 < r) {x y : E n} :
    r • y ∈ subdifferential (innerₗ (E n)) (fun z => (F K z : EReal)) (r • x) ↔
      y ∈ subdifferential (innerₗ (E n)) (fun z => (F K z : EReal)) x := by
  rw [sub_iff, sub_iff]
  have hi (z : E n) : F K (r • x) + (⟪r • z,r • y⟫ - ⟪r • x,r • y⟫) ≤ F K (r • z) ↔
      F K x + (⟪z,y⟫ - ⟪x,y⟫) ≤ F K z := by
    simp only [F,K.innerSupportFun_smul_of_nonneg _ hr.le,real_inner_smul_left,
      real_inner_smul_right]
    conv_rhs => rw [← mul_le_mul_iff_right₀ (sq_pos_of_pos hr)]
    ring_nf
  constructor
  · exact fun h z => (hi z).mp (h _)
  · intro h z
    have hz := (hi (r⁻¹ • z)).mpr (h _)
    rwa [smul_inv_smul₀ hr.ne'] at hz

theorem MA_scaled (hK : (0 : E n) ∈ interior (K : Set (E n))) {r : ℝ} (hr : 0 < r)
    {s : Set (E n)} (hs : MeasurableSet s) :
    MA K (r • s) = ENNReal.ofReal (r ^ Module.finrank ℝ (E n)) * MA K s := by
  have he : faceImage K (r • s) = r • faceImage K s := by
    ext y
    simp only [faceImage, mem_subgradientImage_iff, mem_smul_set]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,hy⟩
      refine ⟨r⁻¹ • y, ⟨x,hx,(face_scaled hr).mp ?_⟩,smul_inv_smul₀ hr.ne' y⟩
      rwa [smul_inv_smul₀ hr.ne']
    · rintro ⟨_,⟨x,hx,hy⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,(face_scaled hr).mpr hy⟩
  rw [MA_apply hK (hs.const_smul₀ r), MA_apply hK hs, he, Measure.addHaar_smul_of_nonneg _ hr.le]

end Dar.Rolling
