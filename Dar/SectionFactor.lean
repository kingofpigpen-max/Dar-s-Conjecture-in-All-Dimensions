module

public import Dar.SectionShape

@[expose] public section

/-!
# Recovering the ambient form from a transverse section

Remove the normal component and translate parallel to the face into
the section plane. After rescaling, this recovers the ambient quadratic
form by pullback. The remaining normal coordinate makes the map onto.
-/

open Set ConvexBody
open scoped RealInnerProductSpace

namespace Dar.Boundary.Chart.Frame
open Competitor Ellipsoid

variable {n j : ℕ} {F : Frame n j} {u : U n} {V : Submodule ℝ (E n)}

private theorem lift_part (v : E n) (hv : F.index v = 0) :
    F.lift (F.part v) = v := by
  simpa only [hv,point,Submodule.coe_zero,zero_add] using F.point_index v

private theorem unit_inner (u : U n) : ⟪u.val,u.val⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp u.property,one_pow]

private theorem proj_tangent (u : U n) (x : E n) : ⟪u.val,unitDeriv u.val x⟫ = 0 :=
  unitDeriv_inner (ne_zero_of_mem_unit_sphere u) x

theorem factor (hv : ∀ x ∈ V, ⟪u.val,x⟫ = 0)
    (hi : Function.Bijective (fun x : V => F.index x.val)) (hp : F.part u.val ≠ 0) :
    ∃ T : E n →ₗ[ℝ] E j, Function.Surjective T ∧
      ∀ W : E n →L[ℝ] E n, W.IsPositive → W u.val = 0 → (∀ x ∈ V, W x = 0) →
        ∀ v : E n, ⟪W v,v⟫ = ⟪F.sectionShape u W (T v),T v⟫ := by
  let e := LinearEquiv.ofBijective (F.index.toLinearMap ∘ₗ V.subtype) hi
  let P := unitDeriv u.val
  let J : E n →ₗ[ℝ] E n := V.subtype ∘ₗ e.symm.toLinearMap ∘ₗ F.index.toLinearMap
  let R : E n →ₗ[ℝ] E n := P.toLinearMap - J ∘ₗ P.toLinearMap
  let s := Real.sqrt ‖F.part u.val‖
  let d := F.direction u
  let T : E n →ₗ[ℝ] E j := s • (F.part.toLinearMap ∘ₗ R) +
    (innerSL ℝ u.val).toLinearMap.smulRight d.val
  have hs : 0 < s := Real.sqrt_pos.mpr (norm_pos_iff.mpr hp)
  have hJ (x : E n) : J x ∈ V := (e.symm (F.index x)).property
  have hJ' (x : E n) : F.index (J x) = F.index x := e.apply_symm_apply _
  have hR (x : E n) : R x = P x - J (P x) := rfl
  have hR' (x : E n) : F.index (R x) = 0 := by rw [hR,map_sub,hJ',sub_self]
  have hR₀ (x : E n) : ⟪u.val,R x⟫ = 0 := by
    rw [hR,inner_sub_right,proj_tangent,hv _ (hJ _),sub_zero]
  have ht (x : E n) : T x = s • F.part (R x) + ⟪u.val,x⟫ • d.val := rfl
  refine ⟨T,?_,?_⟩
  · have htu : T u.val = d.val := by
      rw [ht,hR,unit_inner,one_smul]
      simp [P,unitProj_zero]
    have hty (y : E j) (hy : ⟪d.val,y⟫ = 0) : T (F.lift y) = s • y := by
      have hy' : ⟪u.val,F.lift y⟫ = 0 := by
        rw [← F.part_inner,← F.recover u,real_inner_smul_left,hy,mul_zero]
      have hj : J (F.lift y) = 0 := by
        change (e.symm (F.index (F.lift y))).val = 0
        rw [index_lift,map_zero,Submodule.coe_zero]
      rw [ht,hy',zero_smul,add_zero,hR,unitProj_fixed hy',hj,sub_zero,part_lift]
    intro y
    refine ⟨s⁻¹ • F.lift (unitDeriv d.val y) + ⟪d.val,y⟫ • u.val,?_⟩
    rw [map_add,map_smul,hty _ (proj_tangent d _),inv_smul_smul₀ hs.ne',
      map_smul,htu,unitProj,sub_add_cancel]
  intro W hw hu hW v
  have htv : F.tangentLift u (T v) = s • R v := by
    have hr : ⟪d.val,F.part (R v)⟫ = 0 := by
      apply (mul_eq_zero.mp (show ‖F.part u.val‖ * ⟪d.val,F.part (R v)⟫ = 0 by
        rw [← real_inner_smul_left,F.recover,F.part_inner,lift_part _ (hR' _),hR₀])).resolve_left
      exact norm_ne_zero_iff.mpr hp
    change F.lift (unitDeriv d.val (T v)) = _
    rw [ht,map_add,map_smul,unitProj_fixed hr,map_smul,unitProj_zero,smul_zero,
      add_zero,map_smul,lift_part _ (hR' _)]
  have hwr : W (R v) = W v := by
    rw [hR,map_sub,hW _ (hJ _),sub_zero,unitProj,map_sub,map_smul,hu,smul_zero,sub_zero]
  have hself : ⟪W v,R v⟫ = ⟪W v,v⟫ := by
    rw [hw.inner_left_eq_inner_right,hwr,← hw.inner_left_eq_inner_right]
  rw [sectionShape_inner,htv,map_smul,hwr,real_inner_smul_left,real_inner_smul_right,hself,
    ← mul_assoc s,show s*s = ‖F.part u.val‖ by exact Real.mul_self_sqrt (norm_nonneg _),
    inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hp)]

end Dar.Boundary.Chart.Frame
