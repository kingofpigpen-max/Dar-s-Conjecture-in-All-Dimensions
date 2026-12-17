module

public import Dar.ConeGauge
public import Dar.ConeIntegral

@[expose] public section

/-!
# The homogeneous lift of a boundary map

Lift a map of boundaries by acting on each ray with the same radial
parameter. The differential of the lift differs from the ambient
differential by a rank-one radial correction.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise
namespace Dar.Boundary
open Competitor

variable {n : ℕ} {K L Y : ConvexBody (E n)} {a b x : E n} {s : ℝ}
  {F : E n → E n} {T : E n →L[ℝ] E n}

/-- The positively homogeneous extension of F from the boundary of K. -/
noncomputable def coneLift (K : ConvexBody (E n)) (F : E n → E n) (a : E n) : E n :=
  gauge (K : Set (E n)) a • F (radial K a)

theorem radial_coneLift (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hj : (0 : E n) ∈ interior (L : Set (E n)))
    (hm : MapsTo F (frontier (K : Set (E n))) (frontier (L : Set (E n)))) (ha : a ≠ 0) :
    radial L (coneLift K F a) = F (radial K a) := by
  rw [coneLift,radial_smul _ _ (radial_gauge_pos hi ha),
    radial_fixed hj (hm (radial_mem_frontier hi ha))]

theorem gauge_coneLift (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hj : (0 : E n) ∈ interior (L : Set (E n)))
    (hm : MapsTo F (frontier (K : Set (E n))) (frontier (L : Set (E n)))) (a : E n) :
    gauge (L : Set (E n)) (coneLift K F a) = gauge (K : Set (E n)) a := by
  by_cases ha : a = 0
  · simp [ha,coneLift]
  rw [coneLift,gauge_smul_of_nonneg (gauge_nonneg _),
    (gauge_eq_one_iff_mem_frontier L.convex (mem_interior_iff_mem_nhds.mp hj)).mpr
      (hm (radial_mem_frontier hi ha)), smul_eq_mul,mul_one]

theorem coneLift_injective (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hj : (0 : E n) ∈ interior (L : Set (E n)))
    (hb : BijOn F (frontier (K : Set (E n))) (frontier (L : Set (E n)))) :
    Function.Injective (coneLift K F) := by
  intro a b he
  have eq : gauge (K : Set (E n)) a = gauge (K : Set (E n)) b := by
    rw [←gauge_coneLift hi hj hb.mapsTo a,he,gauge_coneLift hi hj hb.mapsTo]
  by_cases ha : a = 0
  · by_contra h
    have hb' : b ≠ 0 := fun hb' => h (ha.trans hb'.symm)
    exact (radial_gauge_pos hi hb').ne' (eq.symm.trans (by rw [ha,gauge_zero]))
  have hb' : b ≠ 0 := by
    rintro rfl
    exact (radial_gauge_pos hi ha).ne' (eq.trans gauge_zero)
  have h : radial K a = radial K b := by
    apply hb.injOn (radial_mem_frontier hi ha) (radial_mem_frontier hi hb')
    rw [←radial_coneLift hi hj hb.mapsTo ha,he,radial_coneLift hi hj hb.mapsTo hb']
  calc
    a = gauge (K : Set (E n)) a • radial K a := (gauge_radial hi ha).symm
    _ = b := by rw [eq,h,gauge_radial hi hb']

theorem coneLift_image (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hj : (0 : E n) ∈ interior (L : Set (E n)))
    (hb : BijOn F (frontier (K : Set (E n))) (frontier (L : Set (E n)))) :
    coneLift K F '' (K : Set (E n)) = (L : Set (E n)) := by
  have hm (C : ConvexBody (E n)) (hc : (0 : E n) ∈ interior (C : Set (E n)))
      {y : E n} (hy : y ∈ frontier (C : Set (E n))) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
      r • y ∈ C := by
    simpa using C.convex (C.isClosed.frontier_subset hy) (interior_subset hc)
      hr (sub_nonneg.mpr hr') (show r+(1-r) = 1 by ring)
  ext b
  constructor
  · rintro ⟨a,ha,rfl⟩
    by_cases h : a = 0
    · simpa [coneLift,h] using interior_subset hj
    exact hm L hj (hb.mapsTo (radial_mem_frontier hi h)) (gauge_nonneg _) (gauge_le_one_of_mem ha)
  · intro h
    by_cases hz : b = 0
    · exact ⟨0,interior_subset hi,by simp [coneLift,hz]⟩
    obtain ⟨x,hx,he⟩ := hb.surjOn (radial_mem_frontier hj hz)
    have hp := radial_gauge_pos hj hz
    refine ⟨_,hm K hi hx hp.le (gauge_le_one_of_mem h),?_⟩
    rw [coneLift,radial_smul _ _ hp,radial_fixed hi hx,he,gauge_smul_of_nonneg hp.le,
      (gauge_eq_one_iff_mem_frontier K.convex (mem_interior_iff_mem_nhds.mp hi)).mpr hx,
      smul_eq_mul,mul_one,gauge_radial hj hz]

variable [NeZero n]

theorem hasFDerivAt_coneLift (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) (ha : a ≠ 0)
    (hd : HasFDerivAt F T (radial K a)) :
    HasFDerivAt (coneLift K F)
      (T + (coneCovector K a).smulRight (F (radial K a) - T (radial K a))) a := by
  have hg := hasFDerivAt_gauge_parallel hi hs he ha
  have hr : DifferentiableAt ℝ (radial K) a :=
    (hg.differentiableAt.inv (radial_gauge_pos hi ha).ne').smul differentiableAt_id
  have hf := hg.fun_smul (hd.comp a hr.hasFDerivAt)
  have hI : HasFDerivAt id
      (gauge (K : Set (E n)) a • fderiv ℝ (radial K) a +
       (coneCovector K a).smulRight (radial K a)) a := by
    apply (hg.fun_smul hr.hasFDerivAt).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds ha] with b hb
    exact (gauge_radial hi hb).symm
  have heq := hI.unique (hasFDerivAt_id _)
  convert hf using 1
  · rfl
  ext v : 1
  have hv := DFunLike.congr_fun heq v
  change gauge (K : Set (E n)) a • fderiv ℝ (radial K) a v +
    (coneCovector K a v) • radial K a = v at hv
  change T v + coneCovector K a v • (F (radial K a) - T (radial K a)) =
    gauge (K : Set (E n)) a • T (fderiv ℝ (radial K) a v) +
    coneCovector K a v • F (radial K a)
  have h := congrArg T hv
  rw [map_add,map_smul,map_smul] at h
  rw [←h,smul_sub]
  abel

theorem det_coneLift (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) (ha : a ≠ 0)
    (hd : HasFDerivAt F T (radial K a))
    (hp : ∀ v, ⟪(normal K (radial K a)).val,T v⟫ = ⟪(normal K (radial K a)).val,v⟫) :
    (fderiv ℝ (coneLift K F) a).det =
      coneCovector K a (F (radial K a)) * T.det := by
  rw [(hasFDerivAt_coneLift hi hs he ha hd).fderiv]
  exact det_radial_update (coneCovector K a) T (radial K a) (F (radial K a))
    (coneCovector_radial hi ha) (fun v => congrArg
      (fun r : ℝ => (⟪(normal K (radial K a)).val,radial K a⟫)⁻¹ * r) (hp v))

end Dar.Boundary
