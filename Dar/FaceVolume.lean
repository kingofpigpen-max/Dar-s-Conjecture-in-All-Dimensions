module

public import Dar.SmoothSummand
public import Dar.WedgeDeterminant
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

/-!
# Sliding a set of normal rays by supporting points

For a smooth summand, displacement by its supporting point preserves
the normal and the distance to the corresponding core. The ambient
Jacobian is at least one, even when the initial core has empty interior.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary.Face
open Competitor SmoothSummand

private theorem trace_comp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {A B : V →ₗ[ℝ] V} (ha : A.IsPositive) (hb : B.IsPositive) :
    0 ≤ LinearMap.trace ℝ V (A ∘ₗ B) := by
  let e := hb.isSymmetric.eigenvectorBasis (rfl : Module.finrank ℝ V = _)
  let c := hb.isSymmetric.eigenvalues (rfl : Module.finrank ℝ V = _)
  rw [LinearMap.trace_eq_sum_inner _ e]
  apply Finset.sum_nonneg
  intro i _
  have he : B (e i) = c i • e i := hb.isSymmetric.apply_eigenvectorBasis rfl i
  rw [LinearMap.comp_apply,he,map_smul,real_inner_smul_right]
  exact mul_nonneg (hb.nonneg_eigenvalues rfl i) (ha.inner_nonneg_right _)

theorem det_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {A B : V →ₗ[ℝ] V}
    (ha : A.IsPositive) (hb : B.IsPositive) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ |LinearMap.det (1+t • (A ∘ₗ B))| := by
  have h₀ : |LinearMap.det (1+(0:ℝ) • (A ∘ₗ B))| = 1 := by simp
  rw [← h₀,Wedge.multiplier ha hb le_rfl,Wedge.multiplier ha hb ht]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ le_rfl ht i)
    (trace_comp (Wedge.positive ha i) (Wedge.positive hb i))

variable {n : ℕ} [NeZero n] {Y B : ConvexBody (E n)} {t : ℝ} {x : E n}

theorem direction_ray {u : U n} (hx : (u,x) ∈ bundle Y) (ht : 0 < t) :
    gaussDirection Y (x+t • u.val) = u := by
  have hp : 0 < coreDist Y (x+t • u.val) := by rw [coreDist_ray hx ht.le]; exact ht
  exact Subtype.ext ((gaussDirection_val hp).trans (gauss_ray hx ht))

theorem direction_bundle (hx : 0 < coreDist Y x) :
    (gaussDirection Y x,nearest Y x) ∈ bundle Y := by
  have he : gaussDirection Y x = ⟨gauss Y x,
      mem_sphere_zero_iff_norm.mpr (norm_gauss hx)⟩ := Subtype.ext (gaussDirection_val hx)
  rw [he]
  exact gauss_bundle hx

theorem direction_decomp (hx : 0 < coreDist Y x) :
    nearest Y x + coreDist Y x • (gaussDirection Y x).val = x := by
  rw [gaussDirection_val hx,gauss_decomp]

theorem direction_slide (hb : B.IsC2Plus) (ht : 0 ≤ t) (hx : 0 < coreDist Y x) :
    gaussDirection (Y+t • B) (summandMap Y (point B) t x) = gaussDirection Y x := by
  have h := direction_ray (bundle_add_summand (direction_bundle hx) (supporting hb _) ht) hx
  rw [add_right_comm,direction_decomp hx] at h
  exact h

omit [NeZero n] in
theorem core_pos_iff : 0 < coreDist Y x ↔ x ∉ Y := by
  constructor
  · exact fun h hx => h.not_ge ((mem_parallel_iff le_rfl).mp (parallel_subset Y 0 hx))
  · exact fun h => norm_pos_iff.mpr fun he =>
      h ((sub_eq_zero.mp he).symm ▸ nearest_mem Y x)

theorem volume_smooth (hb : B.IsC2Plus) (ht : 0 ≤ t)
    {S : Set (E n)} (hs : MeasurableSet S) (hp : ∀ x ∈ S, 0 < coreDist Y x) :
    volume S ≤ volume (summandMap Y (point B) t '' S) := by
  let D := S ∩ {x | DifferentiableAt ℝ (gauss Y) x}
  have hD : MeasurableSet D := hs.inter (measurableSet_of_differentiableAt ℝ _)
  have he : volume S = volume D := by
    apply measure_congr
    filter_upwards [gauss_ae_volume Y] with x hx
    exact ⟨fun h => ⟨h,hx (core_pos_iff.mp (hp _ h))⟩,fun h => h.1⟩
  let J := fun x => ContinuousLinearMap.id ℝ (E n) +
    t • (SmoothSummand.radius B (gaussDirection Y x).val).comp (shape Y x)
  have hd : ∀ x ∈ D, HasFDerivWithinAt (summandMap Y (point B) t) (J x) D x :=
    fun x hx => (hasFDerivAt_summandMap (hp x hx.1) hx.2 (point_deriv hb) t).hasFDerivWithinAt
  have hi : InjOn (summandMap Y (point B) t) D := by
    intro x hx y hy h
    have h' := congrArg (gaussDirection (Y+t • B)) h
    rw [direction_slide hb ht (hp _ hx.1),direction_slide hb ht (hp _ hy.1)] at h'
    rw [summandMap,summandMap,h'] at h
    exact add_right_cancel h
  refine le_trans ?_ ((lintegral_abs_det_fderiv_le_addHaar_image volume hD hd hi).trans
    (measure_mono (Set.image_mono inter_subset_left)))
  rw [he,← Measure.restrict_apply_univ,← one_mul ((volume.restrict D) univ),← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hD] with x hx
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (det_bound (radius_positive hb (gaussDirection Y x)).toLinearMap
    (shape_positive (hp _ hx.1) hx.2).toLinearMap ht)

end Dar.Boundary.Face
