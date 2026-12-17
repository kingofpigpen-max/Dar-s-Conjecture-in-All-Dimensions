module

public import Dar.GraphShadow
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

/-!
# Projected area of a Borel patch

Flatten the radial cone over an upper patch into its vertical prism.
The radial integral cancels the support factor of the Jacobian.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor

variable {n : ℕ} [NeZero n] {K : ConvexBody (E n)} {e : U n} {x : E n} {S : Set (E n)}

omit [NeZero n] in
private theorem Upper.ray_ne (h : Upper K e S) (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hx : radial K x ∈ S) : x ≠ 0 := by
  rintro rfl
  have hf := h.frontier hx
  rw [show radial K 0 = 0 by simp [radial]] at hf
  exact hf.2 hi

private theorem Upper.prism_inj (h : Upper K e S) (hi : (0 : E n) ∈ interior (K : Set (E n))) :
    InjOn (prismMap K e.val) ((K : Set (E n)) ∩ radial K ⁻¹' S) := by
  rintro a ha b hb he
  obtain ⟨hr,hg⟩ := h.prism_eq ha.2 hb.2 he
  have he' := (pow_left_inj₀ (gauge_nonneg _) (gauge_nonneg _) (NeZero.ne n)).mp hg
  rw [← gauge_radial hi (h.ray_ne hi ha.2),hr,he',gauge_radial hi (h.ray_ne hi hb.2)]

private theorem Upper.prism_image (h : Upper K e S) (hi : (0 : E n) ∈ interior (K : Set (E n))) :
    prismMap K e.val '' ((K : Set (E n)) ∩ radial K ⁻¹' S) = prism e S := by
  ext y
  constructor
  · rintro ⟨a,ha,rfl⟩
    have hp := radial_gauge_pos hi (h.ray_ne hi ha.2)
    exact ⟨_,ha.2,_,⟨pow_pos hp _,pow_le_one₀ hp.le (gauge_le_one_of_mem ha.1)⟩,rfl⟩
  · rintro ⟨x,hx,r,hr,rfl⟩
    let t := r ^ (n : ℝ)⁻¹
    have ht : 0 < t := Real.rpow_pos_of_pos hr.1 _
    have ht' : t^n = r := Real.rpow_inv_natCast_pow hr.1.le (NeZero.ne n)
    have hle : t ≤ 1 :=
      le_of_pow_le_pow_left₀ (NeZero.ne n) zero_le_one (by rw [ht',one_pow]; exact hr.2)
    have hf := h.frontier hx
    have hm : t • x ∈ K := by
      simpa using K.convex (K.isClosed.frontier_subset hf) (interior_subset hi)
        ht.le (sub_nonneg.mpr hle) (show t+(1-t) = 1 by ring)
    have he : radial K (t • x) = x := (radial_smul _ _ ht).trans (radial_fixed hi hf)
    refine ⟨_,⟨hm,show radial K (t • x) ∈ S from he.symm ▸ hx⟩,?_⟩
    rw [prismMap,he,gauge_smul_of_nonneg ht.le,
      (gauge_eq_one_iff_mem_frontier K.convex (mem_interior_iff_mem_nhds.mp hi)).mpr hf,
      smul_eq_mul,mul_one,ht']

private noncomputable def factor (K : ConvexBody (E n)) (e : U n) (x : E n) :=
  |(n:ℝ) * (⟪(normal K x).val,x⟫⁻¹ * ⟪(normal K x).val,e.val⟫)|

private theorem Upper.volume_cone (h : Upper K e S) (hr : Regular K)
    (hi : (0 : E n) ∈ interior (K : Set (E n))) (hs : MeasurableSet S) :
    volume.real (project e '' S) =
      ∫ a in (K : Set (E n)), (S.indicator (factor K e)) (radial K a) := by
  have hm := K.isCompact.measurableSet.inter (hs.preimage (radial_measurable hi))
  have hd : ∀ x ∈ ((K : Set (E n)) ∩ radial K ⁻¹' S),
      HasFDerivWithinAt (prismMap K e.val) (fderiv ℝ (prismMap K e.val) x)
        ((K : Set (E n)) ∩ radial K ⁻¹' S) x :=
    fun x hx => (hr.prism_deriv hi (h.ray_ne hi hx.2) e.val).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul volume hm hd
    (h.prism_inj hi) (fun _ => (1:ℝ))
  rw [h.prism_image hi,setIntegral_const,smul_eq_mul,mul_one,Measure.real,h.volume_prism hs] at hcv
  have he (a : E n) : (S.indicator (factor K e)) (radial K a) =
      (radial K ⁻¹' S).indicator (fun a => factor K e (radial K a)) a := by
    by_cases ha : radial K a ∈ S <;> simp [ha]
  simp_rw [he]
  rw [Measure.real,hcv,setIntegral_indicator (hs.preimage (radial_measurable hi))]
  refine setIntegral_congr_fun hm ?_
  intro a ha
  dsimp only
  rw [smul_eq_mul,mul_one,hr.prism_det hi (h.ray_ne hi ha.2)]
  rfl

theorem Upper.projection_zero (h : Upper K e S) (hn : 2 ≤ n) (hr : Regular K)
    (hi : (0 : E n) ∈ interior (K : Set (E n))) (hs : MeasurableSet S) :
    volume.real (project e '' S) = ∫ x in S, ⟪(normal K x).val,e.val⟫ ∂surf K := by
  classical
  have hN := continuous_subtype_val.comp_continuousOn (hr.continuous_normal ⟨0,hi⟩)
  have hc : ContinuousOn (factor K e) (_root_.frontier (K : Set (E n))) :=
    ((continuousOn_const (c := (n:ℝ))).mul (((hN.inner continuousOn_id).inv₀
      fun _ hx => (normal_inner_pos hi hx).ne').mul (hN.inner (continuousOn_const (c := e.val))))).abs
  have hm : Measurable (S.indicator (factor K e)) := by
    have he : S.indicator (factor K e) = S.piecewise (factor K e) (fun _ => 0) := by
      funext x
      by_cases hx : x ∈ S <;> simp [hx]
    rw [he]
    exact (hc.mono h.frontier).measurable_piecewise continuousOn_const hs
  have hb : ∃ C : ℝ, ∀ x ∈ _root_.frontier (K : Set (E n)), ‖S.indicator (factor K e) x‖ ≤ C := by
    obtain ⟨c,hc'⟩ := (K.isCompact.of_isClosed_subset isClosed_frontier
      K.isClosed.frontier_subset).exists_bound_of_continuousOn hc
    refine ⟨max c 0,fun x hx => ?_⟩
    by_cases hx' : x ∈ S
    · rw [indicator_of_mem hx']
      exact (hc' _ hx).trans (le_max_left _ _)
    rw [indicator_of_notMem hx',norm_zero]
    exact le_max_right _ _
  rw [h.volume_cone hr hi hs,cone_integral hn hi _ hm hb,← integral_const_mul,← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [ae_frontier _] with x hx
  by_cases hx' : x ∈ S
  · obtain ⟨u,hu,hu'⟩ := h hx'
    have hp := normal_inner_pos hi hx
    rw [indicator_of_mem hx',indicator_of_mem hx',factor,hr.normal_eq ⟨0,hi⟩ hu]
    rw [hr.normal_eq ⟨0,hi⟩ hu] at hp
    rw [abs_of_pos (by positivity)]
    field_simp
  simp only [indicator_of_notMem hx',mul_zero]



omit [NeZero n] in
theorem Upper.translate (h : Upper K e S) (z : E n) : Upper (z +ᵥ K) e (z +ᵥ S) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨u,hu,hp⟩ := h hx
  exact ⟨u,mem_bundle_iff.mpr ((normal_shift_iff _ _ _ _).mpr (mem_bundle_iff.mp hu)),hp⟩

theorem Upper.projection (h : Upper K e S) (hn : 2 ≤ n) (hr : Regular K)
    (hi : (interior (K : Set (E n))).Nonempty) (hs : MeasurableSet S) :
    volume.real (project e '' S) = ∫ x in S, ⟪(normal K x).val,e.val⟫ ∂surf K := by
  obtain ⟨a,ha⟩ := hi
  let z := -a
  have h₀ : (0 : E n) ∈ interior (↑(z +ᵥ K) : Set (E n)) := by
    rw [coe_vadd,interior_vadd]; exact ⟨a,ha,neg_add_cancel a⟩
  have hz : MeasurableSet (z +ᵥ S) :=
    hs.image_of_continuousOn_injOn (continuous_const.add continuous_id).continuousOn
      (add_right_injective z).injOn
  have hp := (h.translate z).projection_zero hn (hr.translate z) h₀ hz
  have he : project e '' (z +ᵥ S) = (project e z) +ᵥ (project e '' S) := by
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨_,⟨y,hy,rfl⟩,(map_add _ _ _).symm⟩
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨_,⟨y,hy,rfl⟩,map_add _ _ _⟩
  have hm : AEMeasurable (fun x => ⟪(normal (z +ᵥ K) x).val,e.val⟫)
      (surf (z +ᵥ K)) :=
    (show Continuous (fun u : U n => ⟪u.val,e.val⟫) by fun_prop).measurable.comp_aemeasurable
      (ae_normal hn ⟨0,h₀⟩)
  rw [← (surf_shift K z).map_eq] at hm
  rw [he,Measure.real,measure_vadd,← integral_indicator hz,
    ← (surf_shift K z).map_eq,integral_map (surf_shift K z).measurable.aemeasurable
      (hm.indicator hz).aestronglyMeasurable] at hp
  rw [Measure.real,hp,← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [ae_shift hn ⟨a,ha⟩ z] with x hx
  change normal (z +ᵥ K) (z+x) = normal K x at hx
  have he' : z+x ∈ z +ᵥ S ↔ x ∈ S := by
    change z+x ∈ (z+·) '' S ↔ _
    exact (add_right_injective z).mem_set_image
  by_cases h' : x ∈ S
  · rw [indicator_of_mem (he'.mpr h'),indicator_of_mem h',hx]
  · rw [indicator_of_notMem (mt he'.mp h'),indicator_of_notMem h']

end Dar.Boundary.Chart
