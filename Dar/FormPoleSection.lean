module

public import Dar.FormAmbient

@[expose] public section

/-!
# An oriented atlas for the positive region

The coordinate sections and their lifts are constructed here from
two homogeneous functions. The Hessian condition is imposed only
on the support function. A chart centred at a point evaluates its
Jacobian and all coefficients at the origin of its model plane.
-/

open TauCeti Module Metric Bundle Filter ContinuousLinearMap
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace Dar.Forms.Projective.Pole

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {n : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  (u : sphere (0 : W) 1)

def patch (F H : W → ℝ) : SpherePatch W n where
  b := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  ψ := ψ o u
  smooth := ψ_smooth o u
  F := F ∘ lift o u
  B := H ∘ lift o u

variable [FiniteDimensional ℝ W] {F H : W → ℝ}
  (hF : Defining F) (hH : Support H)

def chart (hF : Defining F) (hH : Support H) : SphereSection W n where
  P := patch o u F H
  U := {v | 0 < onSphere F v} ∩ {v | 0 < ⟪(u : W),(v : W)⟫}
  σ := σ o u
  isOpen := (isOpen_lt continuous_const (hF.onSphere_smooth (n := n)).continuous).inter
    (isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val))
  smooth _ hv := σ_smooth o u hv.2
  right _ hv := ψ_σ o u hv.2
  left v _ := Eventually.of_forall (σ_ψ o u)
  defining v _ := (hF.smooth _ (lift_ne o u (σ o u v))).comp _
    ((lift_smooth o u).contDiffAt.of_le (by norm_num))
  positive v hv := by
    change 0 < F (lift o u (σ o u v))
    rw [lift_homogeneous o u hF.homogeneous,ψ_σ o u hv.2]
    exact mul_pos (radius_pos _ _ _) hv.1
  support v _ := (hH.smooth _ (lift_ne o u (σ o u v))).comp _
    ((lift_smooth o u).contDiffAt.of_le (by norm_num))
  convex v _ := lift_pos o u hH (σ o u v)

def radial : RadialLift o (chart o u hF hH) where
  base := u
  L := horizontal o u
  normal := innerSL ℝ (u : W)
  coords := coords o u
  radius := radius o u
  positive := radius_pos o u
  lift := lift_eq o u
  plane := height o u
  read := coords_lift o u
  oriented := oriented o u

theorem homogeneous : (radial o u hF hH).Homogeneous (onSphere F) (onSphere H) :=
  fun x _ => ⟨lift_homogeneous o u hF.homogeneous x,lift_homogeneous o u hH.homogeneous x⟩

theorem mem_center (hu : 0 < onSphere F u) : u ∈ (chart o u hF hH).U :=
  ⟨hu,by rw [Set.mem_ofPred_eq,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow]; norm_num⟩

theorem compatible (v w : sphere (0 : W) 1) (hu : w ∈ (chart o u hF hH).U)
    (hv : w ∈ (chart o v hF hH).U) : (chart o u hF hH).Compatible (chart o v hF hH) w :=
  (radial o u hF hH).compatible (radial o v hF hH) rfl
    (homogeneous o u hF hH) (homogeneous o v hF hH) hu hv

include hF hH in
theorem jacobian_zero : (patch o u F H).jacobian o.sphereOrientation 0 = 1 := by
  have h := (radial o u hF hH).jacobian 0
  change (patch o u F H).jacobian o.sphereOrientation 0 = (radius o u 0 ^ (n+2))⁻¹ at h
  simpa only [radius,lift,map_zero,add_zero,norm_eq_of_mem_sphere,one_pow,inv_one] using h

end

end Dar.Forms.Projective.Pole
