module

public import Dar.FormAffineCompatibility

@[expose] public section

/-!
# Affine sections at arbitrary poles of the sphere

A positively oriented orthonormal tangent frame at the pole
determines an affine isometry onto its tangent hyperplane.
Radial projection gives a parametrization of the open hemisphere.
-/

open TauCeti Module Metric Bundle Filter ContinuousLinearMap
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace Dar.Forms.Projective.Pole

noncomputable section

abbrev Plane (n : ℕ) := EuclideanSpace ℝ (Fin (n+1))

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {n : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  (u : sphere (0 : W) 1)

def frame : OrthonormalBasis (Fin (n+1)) ℝ (TangentSpace (𝓡 (n+1)) u) :=
  (o.sphereOrientation.orientationAt u).finOrthonormalBasis (Nat.succ_pos n)
    finrank_euclideanSpace_fin

theorem frame_oriented : (frame o u).toBasis.orientation = o.sphereOrientation.orientationAt u :=
  (o.sphereOrientation.orientationAt u).finOrthonormalBasis_orientation (Nat.succ_pos n)
    (show finrank ℝ (TangentSpace (𝓡 (n+1)) u) = n+1 from finrank_euclideanSpace_fin)

def horizontal : Plane n →L[ℝ] W :=
  (mvfderiv (𝓡 (n+1)) ((↑) : sphere (0 : W) 1 → W) u).comp
    (frame o u).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem horizontal_inner (x y : Plane n) :
    ⟪horizontal o u x,horizontal o u y⟫ = ⟪x,y⟫ := by
  exact (inner_tangentSpace_sphere u _ _).symm.trans ((frame o u).repr.symm.inner_map_map x y)

theorem horizontal_orthogonal (x : Plane n) : ⟪(u : W),horizontal o u x⟫ = 0 :=
  inner_coe_mvfderiv_subtypeVal_sphere u _

theorem horizontal_surj {v : W} (hv : ⟪(u : W),v⟫ = 0) :
    ∃ x : Plane n, horizontal o u x = v := by
  have h : v ∈ (mvfderiv (𝓡 (n+1)) ((↑) : sphere (0 : W) 1 → W) u).range := by
    rw [range_mvfderiv_subtypeVal]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv
  obtain ⟨w,rfl⟩ := h
  refine ⟨(frame o u).repr w,?_⟩
  change mvfderiv _ _ _ ((frame o u).repr.symm ((frame o u).repr w)) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem oriented :
    o.volumeForm (Fin.cons (u : W)
      (horizontal o u ∘ EuclideanSpace.basisFun (Fin (n+1)) ℝ)) = 1 := by
  have he := riemannianVolumeForm_apply_orthonormal o.sphereOrientation u (frame o u)
    (frame_oriented o u)
  rw [round_volume,Orientation.sphereVolumeForm_apply] at he
  have hb (i) : horizontal o u ((EuclideanSpace.basisFun (Fin (n+1)) ℝ) i) =
      mvfderiv (𝓡 (n+1)) ((↑) : sphere (0 : W) 1 → W) u (frame o u i) := by
    change mvfderiv _ _ _ ((frame o u).repr.symm _) = _
    rw [EuclideanSpace.basisFun_apply,OrthonormalBasis.repr_symm_single]
  simp only [Function.comp_def,hb]
  exact he

def lift (x : Plane n) : W := (u : W) + horizontal o u x

theorem height (x : Plane n) : ⟪(u : W),lift o u x⟫ = 1 := by
  rw [lift,inner_add_right,horizontal_orthogonal,add_zero,real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere,one_pow]

theorem lift_ne (x : Plane n) : lift o u x ≠ 0 := by
  intro h
  have he := height o u x
  rw [h,inner_zero_right] at he
  exact zero_ne_one he

theorem lift_smooth : ContDiff ℝ ∞ (lift o u) :=
  contDiff_const.add (horizontal o u).contDiff

def radius (x : Plane n) : ℝ := ‖lift o u x‖

theorem radius_pos (x : Plane n) : 0 < radius o u x := norm_pos_iff.mpr (lift_ne o u x)

theorem radius_smooth : ContDiff ℝ ∞ (radius o u) :=
  (lift_smooth o u).norm ℝ (lift_ne o u)

def ψ (x : Plane n) : sphere (0 : W) 1 :=
  ⟨(radius o u x)⁻¹ • lift o u x,by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr
      (radius_pos o u x))]
    exact inv_mul_cancel₀ (radius_pos o u x).ne'⟩

theorem ψ_smooth : ContMDiff 𝓘(ℝ, Plane n) (𝓡 (n+1)) 3 (ψ o u) :=
  (((radius_smooth o u).inv (fun x => (radius_pos o u x).ne')).smul (lift_smooth o u)
    |>.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ ∞)).contMDiff.codRestrict_sphere
      (fun x => (ψ o u x).property)

theorem lift_eq (x : Plane n) : radius o u x • (ψ o u x : W) = lift o u x :=
  smul_inv_smul₀ (radius_pos o u x).ne' _

end

end Dar.Forms.Projective.Pole
