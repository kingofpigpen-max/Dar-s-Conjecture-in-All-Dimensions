module

public import Dar.DiskFactor

@[expose] public section

/-!
# The mixed area measure of a disk and a convex body

On the great circle perpendicular to the disk this measure is a
constant multiple of the perimeter measure of the planar projection.
The constant is the same for every projected body.
-/

open MeasureTheory Metric Set ConvexBody Filter Topology Convex
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary.Ellipsoid
open Competitor

variable {k : ℕ} (V : Submodule ℝ (E (k+2))) (e : Vᗮ ≃ₗᵢ[ℝ] E 2)
  (K L : ConvexBody (E (k+2)))

noncomputable def liftPlane (y : E 2) : E (k+2) := (e.symm y).val

theorem plane_lift (y : E 2) : planeMap V e (liftPlane V e y) = y := by
  change e (Vᗮ.orthogonalProjectionOnto (e.symm y).val) = y
  rw [show Vᗮ.orthogonalProjectionOnto (e.symm y).val = e.symm y from
    Subtype.ext (Submodule.starProjection_eq_self_iff.mpr (e.symm y).property),
    e.apply_symm_apply]

theorem support_projection (y : E 2) :
    (K.map (planeMap V e)).innerSupportFun y = K.innerSupportFun (liftPlane V e y) := by
  have he (x : E (k+2)) : ⟪planeMap V e x,y⟫ = ⟪x,liftPlane V e y⟫ := by
    have hp := Vᗮ.starProjection_inner_eq_zero x _ (e.symm y).property
    rw [inner_sub_left,sub_eq_zero] at hp
    change ⟪e (Vᗮ.orthogonalProjectionOnto x),y⟫ = ⟪x,(e.symm y).val⟫
    rw [hp]
    exact (congrArg (fun a => ⟪e (Vᗮ.orthogonalProjectionOnto x),a⟫)
      (e.apply_symm_apply y).symm).trans (e.inner_map_map _ _)
  apply le_antisymm
  · apply innerSupportFun_le_iff.mpr
    intro z hz
    change z ∈ (K.map (planeMap V e) : Set (E 2)) at hz
    rw [coe_map] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    rw [he]
    exact K.inner_le_innerSupportFun _ hx
  · apply innerSupportFun_le_iff.mpr
    intro x hx
    rw [← he]
    apply (K.map (planeMap V e)).inner_le_innerSupportFun
    change planeMap V e x ∈ (K.map (planeMap V e) : Set (E 2))
    rw [coe_map]
    exact ⟨x,hx,rfl⟩

noncomputable def liftNormal (u : U 2) : U (k+2) :=
  ⟨liftPlane V e u.val, mem_sphere_zero_iff_norm.mpr (by
    rw [liftPlane,Submodule.norm_coe,e.symm.norm_map]
    exact mem_sphere_zero_iff_norm.mp u.property)⟩

theorem liftNormal_embedding : MeasurableEmbedding (liftNormal V e) := by
  have hc : Continuous (liftNormal V e) :=
    by
      apply continuous_induced_rng.mpr
      change Continuous (fun u : U 2 => (e.symm u.val).val)
      fun_prop
  have h : Function.Injective (liftNormal V e) := by
    intro x y h
    have hx := congrArg (fun u : U (k+2) => planeMap V e u.val) h
    change planeMap V e (liftPlane V e x.val) = planeMap V e (liftPlane V e y.val) at hx
    rw [plane_lift,plane_lift] at hx
    exact Subtype.ext hx
  exact (hc.isClosedEmbedding h).measurableEmbedding

noncomputable def diskArea : Measure (U (k+2)) :=
  mixedSurfaceAreaMeasure (Function.update (fun _ : Fin (k+1) => body V.starProjection) 0 K)

instance : IsFiniteMeasure (diskArea V K) := by unfold diskArea; infer_instance

noncomputable def planeFactor : ℝ :=
  (((k+1 : ℕ) : ℝ)+1) * diskVolume V / (((k+2).choose k : ℝ) * 2)

theorem planeFactor_pos : 0 < planeFactor V := by
  have hc : 0 < (k+2).choose k := Nat.choose_pos (by omega)
  have := diskVolume_pos V
  unfold planeFactor
  positivity

private theorem swap_two (X Y : ConvexBody (E 2)) :
    mixedVolume (Fin.cons (X : Set (E 2)) (fun _ : Fin 1 => (Y : Set (E 2)))) =
      mixedVolume (Fin.cons (Y : Set (E 2)) (fun _ : Fin 1 => (X : Set (E 2)))) := by
  rw [← mixedVolume_comp_equiv _ (Equiv.swap 0 1)]
  congr 1
  funext i
  fin_cases i <;> simp

theorem diskArea_eq (hv : Module.finrank ℝ V = k) :
    diskArea V K = ENNReal.ofReal (planeFactor V) •
      (areaMeasure 1 (K.map (planeMap V e))).map (liftNormal V e) := by
  have : IsFiniteMeasure (ENNReal.ofReal (planeFactor V) •
      (areaMeasure 1 (K.map (planeMap V e))).map (liftNormal V e)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  apply Convex.measure_eq_of_integral_innerSupportFun_eq
  intro Y
  have hc : Continuous (fun u : U (k+2) => Y.innerSupportFun u.val) :=
    continuous_innerSupportFun_sphere Y
  rw [diskArea,integral_innerSupportFun_mixedSurfaceAreaMeasure,
    integral_smul_measure,ENNReal.toReal_ofReal (planeFactor_pos V).le,smul_eq_mul,
    integral_map (liftNormal_embedding V e).measurable.aemeasurable hc.aestronglyMeasurable]
  have he (u : U 2) : Y.innerSupportFun (liftNormal V e u).val =
      (Y.map (planeMap V e)).innerSupportFun u.val :=
    (support_projection V e Y u.val).symm
  simp_rw [he]
  rw [areaMeasure_eq_mixedSurfaceAreaMeasure,integral_innerSupportFun_mixedSurfaceAreaMeasure,
    swap_two,planeFactor]
  have hh : 0 < ((k+2).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ k+2)
  rw [Nat.cast_one,show (1:ℝ)+1 = 2 by norm_num]
  field_simp
  rw [mul_comm]
  exact disk_factor V e K Y hv

end Dar.Boundary.Ellipsoid
