module

public import Dar.SectionMotion

@[expose] public section

/-!
# Compression of the shape operator to a section

The orthogonal component of the normal in a section has length ρ.
The second fundamental form of the section is the restriction of the
ambient form to the section tangent plane, divided by ρ.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor ContinuousLinearMap Ellipsoid

variable {n j : ℕ} {v : U j} {T : E j →L[ℝ] E j}

theorem unitProj (v : U j) (x : E j) :
    unitDeriv v.val x = x - ⟪v.val,x⟫ • v.val := by
  rw [unitDeriv_apply,mem_sphere_zero_iff_norm.mp v.property]
  simp

theorem unitProj_fixed {x : E j} (h : ⟪v.val,x⟫ = 0) : unitDeriv v.val x = x := by
  rw [unitProj,h,zero_smul,sub_zero]

theorem unitProj_zero (v : U j) : unitDeriv v.val v.val = 0 := by
  rw [unitProj,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp v.property]
  simp

theorem radius_zero (h : Function.Injective T) (v : U j) : Ellipsoid.radius T v.val v.val = 0 := by
  apply ext_inner_right ℝ
  intro x
  have hh := nonzero h v
  change ⟪(Ellipsoid.radius T v.val).toLinearMap v.val,x⟫ = _
  rw [(radius_positive hh).isSymmetric v.val x,inner_zero_left]
  exact radius_tangent hh x

theorem radius_proj (h : Function.Injective T) (v : U j) (x : E j) :
    Ellipsoid.radius T v.val (unitDeriv v.val x) = Ellipsoid.radius T v.val x := by
  rw [unitProj,map_sub,map_smul,radius_zero h,smul_zero,sub_zero]

theorem unitDeriv_scale {a : ℝ} (ha : 0 < a) (x y : E j) :
    unitDeriv (a • x) y = a⁻¹ • unitDeriv x y := by
  rw [unitDeriv_apply,unitDeriv_apply,norm_smul,Real.norm_of_nonneg ha.le,
    real_inner_smul_left,smul_sub,smul_smul,smul_smul,smul_smul]
  congr 2
  · ring
  · rw [mul_pow]
    field_simp

theorem radius_scale {a : ℝ} (ha : 0 < a) (T : E j →L[ℝ] E j) (x y : E j) :
    Ellipsoid.radius T (a • x) y = a⁻¹ • Ellipsoid.radius T x y := by
  simp only [Ellipsoid.radius,comp_apply,map_smul,unitDeriv_scale ha]

open LinearMap in
theorem rectangular_det (A : E j →ₗ[ℝ] E n) (B : E n →ₗ[ℝ] E j) :
    LinearMap.det (1 + A ∘ₗ B) = LinearMap.det (1 + B ∘ₗ A) := by
  let e := Module.finBasis ℝ (E n)
  let f := Module.finBasis ℝ (E j)
  rw [← det_toMatrix e,← det_toMatrix f,map_add,map_add,toMatrix_one,toMatrix_one,
    toMatrix_comp e f e,toMatrix_comp f e f,Matrix.det_one_add_mul_comm]

namespace Frame
variable {F : Frame n j} {u : U n} {W : E n →L[ℝ] E n}

noncomputable def tangentLift (F : Frame n j) (u : U n) :=
  F.lift.toContinuousLinearMap.comp (unitDeriv (F.direction u).val)

noncomputable def sectionShape (F : Frame n j) (u : U n) (W : E n →L[ℝ] E n) :=
  ‖F.part u.val‖⁻¹ • (adjoint (F.tangentLift u)).comp (W.comp (F.tangentLift u))

theorem tangentLift_adjoint (F : Frame n j) (u : U n) (y : E n) :
    adjoint (F.tangentLift u) y = unitDeriv (F.direction u).val (F.part y) := by
  apply ext_inner_right ℝ
  intro x
  rw [adjoint_inner_left]
  change ⟪y,F.lift (unitDeriv (F.direction u).val x)⟫ = _
  rw [← F.part_inner]
  exact ((unitDeriv_positive (ne_zero_of_mem_unit_sphere (F.direction u))).isSymmetric
    (F.part y) x).symm

theorem sectionShape_pos (F : Frame n j) (u : U n) (hw : W.IsPositive) :
    (F.sectionShape u W).IsPositive :=
  (hw.adjoint_conj (F.tangentLift u)).smul_of_nonneg (by positivity)

theorem sectionShape_zero (F : Frame n j) (u : U n) (W : E n →L[ℝ] E n) :
    F.sectionShape u W (F.direction u).val = 0 := by
  simp only [sectionShape,smul_apply,comp_apply,tangentLift,unitProj_zero,map_zero,smul_zero]

theorem sectionShape_inner (F : Frame n j) (u : U n) (W : E n →L[ℝ] E n) (x y : E j) :
    ⟪F.sectionShape u W x,y⟫ =
      ‖F.part u.val‖⁻¹ * ⟪W (F.tangentLift u x),F.tangentLift u y⟫ := by
  rw [sectionShape,smul_apply,real_inner_smul_left,comp_apply,comp_apply,adjoint_inner_left]

theorem displacement_det (hu : F.part u.val ≠ 0) (h : Function.Injective T)
    (W : E n →L[ℝ] E n) :
    (ContinuousLinearMap.id ℝ _ + F.displacement T u W).det =
    LinearMap.det (1 + (Ellipsoid.radius T (F.direction u).val).toLinearMap ∘ₗ
      (F.sectionShape u W).toLinearMap) := by
  let P := F.tangentLift u
  let R := Ellipsoid.radius T (F.direction u).val
  let D := R.comp (‖F.part u.val‖⁻¹ • (adjoint P).comp W)
  have he : F.displacement T u W = P.comp D := by
    apply ContinuousLinearMap.ext
    intro x
    change F.lift (Ellipsoid.radius T (F.part u.val) (F.part (W x))) =
      F.lift (unitDeriv (F.direction u).val
        (Ellipsoid.radius T (F.direction u).val (‖F.part u.val‖⁻¹ • adjoint (F.tangentLift u) (W x))))
    rw [unitProj_fixed (radius_tangent (nonzero h _) _),map_smul,
      tangentLift_adjoint,radius_proj h]
    nth_rw 1 [← F.recover u]
    rw [radius_scale (norm_pos_iff.mpr hu)]
  rw [he]
  exact rectangular_det P.toLinearMap D.toLinearMap



variable [NeZero n] [NeZero j] {K Y : ConvexBody (E n)} {s δ : ℝ}
  {A : Set (U n)} {D : Set F.Vᗮ}

theorem section_disintegrate (hn : 2 ≤ n) (hj : 2 ≤ j)
    (hi : (interior (K : Set (E n))).Nonempty) (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (h : Function.Injective T) (ha : MeasurableSet A) (hm : MeasurableSet D)
    (he : ∀ u ∈ A, δ ≤ ⟪u.val,F.axis.val⟫) (hδ : 0 < δ) (hd : InjOn F.direction A) :
    (∫⁻ x in patch K A ∩ F.index ⁻¹' D,
      ENNReal.ofReal ⟪(normal K x).val,F.axis.val⟫ *
      ENNReal.ofReal |LinearMap.det (1 +
        (Ellipsoid.radius T (F.direction (normal K x)).val).toLinearMap ∘ₗ
        (F.sectionShape (normal K x) (shape Y x)).toLinearMap)| ∂surf K) =
    ∫⁻ t in D, mass (F.body K t + Ellipsoid.body T) F.vertical (F.represented K A t) := by
  rw [← motion_disintegrate hn hj hi hs hk h ha hm he hδ hd]
  have hr : Regular K := hk.symm ▸ regular_parallel Y hs
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem ((hr.measurable_patch hi ha).inter
    (hm.preimage F.index.continuous.measurable))] with x hx
  obtain ⟨u,hu,hx⟩ := hx.1
  rw [hr.normal_eq hi hx, displacement_det (F.direction_pos (hδ.trans_le (he u hu))).1 h]

end Frame
end Dar.Boundary.Chart
