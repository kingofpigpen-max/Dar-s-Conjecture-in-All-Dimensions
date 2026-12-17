module

public import Dar.FormPoleInverse

@[expose] public section

/-!
# Homogeneous functions on the punctured space

The hypotheses on the support function concern only its ordinary
Euclidean derivatives away from the origin. Strict positivity of
the Hessian transverse to the ray implies positivity on every
affine section.
-/

open TauCeti Module Metric Bundle Filter ContinuousLinearMap
open scoped Manifold ContDiff RealInnerProductSpace Topology

namespace Dar.Forms.Projective

noncomputable section

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {F H : W → ℝ}

/-- A defining function, extended by positive homogeneity. -/
structure Defining (F : W → ℝ) : Prop where
  smooth : ∀ x, x ≠ 0 → ContDiffAt ℝ 2 F x
  homogeneous : ∀ x (r : ℝ), 0 < r → F (r • x) = r * F x

/-- The Euclidean Hessian of a degree-one function has a radial
kernel. Only the other directions are required to be positive. -/
structure Support (H : W → ℝ) : Prop where
  smooth : ∀ x, x ≠ 0 → ContDiffAt ℝ 3 H x
  homogeneous : ∀ x (r : ℝ), 0 < r → H (r • x) = r * H x
  positive : ∀ x, x ≠ 0 → ∀ v, (∀ t : ℝ, v ≠ t • x) → 0 < fderiv ℝ (fderiv ℝ H) x v v

def onSphere (F : W → ℝ) (u : sphere (0 : W) 1) : ℝ := F u

variable {n : ℕ} [Fact (finrank ℝ W = n+1+1)]

theorem Defining.onSphere_smooth (hF : Defining F) :
    ContMDiff (𝓡 (n+1)) 𝓘(ℝ, ℝ) 2 (onSphere F) :=
  fun u => (hF.smooth _ (ne_zero_of_mem_unit_sphere u)).contMDiffAt.comp u (contMDiff_coe_sphere u)

namespace Pole

variable (o : Orientation ℝ W (Fin (n+1+1))) (u : sphere (0 : W) 1)

theorem lift_derivative (x : Plane n) : fderiv ℝ (lift o u) x = horizontal o u :=
  (horizontal o u).hasFDerivAt.const_add (u : W) |>.fderiv

theorem lift_first (hH : ∀ z, z ≠ 0 → ContDiffAt ℝ 2 H z) (x : Plane n) :
    fderiv ℝ (H ∘ lift o u) x = (fderiv ℝ H (lift o u x)).comp (horizontal o u) := by
  rw [fderiv_comp x ((hH _ (lift_ne o u x)).differentiableAt (by norm_num))
    ((lift_smooth o u).differentiable (by simp) x),lift_derivative]

theorem lift_hessian (hH : ∀ z, z ≠ 0 → ContDiffAt ℝ 2 H z) (x v w : Plane n) :
    ⟪hessian (H ∘ lift o u) x v,w⟫ =
      fderiv ℝ (fderiv ℝ H) (lift o u x) (horizontal o u v) (horizontal o u w) := by
  let C := (compL ℝ (Plane n) W ℝ).flip (horizontal o u)
  have he : fderiv ℝ (H ∘ lift o u) = C ∘ (fderiv ℝ H ∘ lift o u) :=
    funext (lift_first o u hH)
  have hd : DifferentiableAt ℝ (fderiv ℝ H) (lift o u x) :=
    ((hH _ (lift_ne o u x)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hl := (lift_smooth o u).differentiable (by simp) x
  rw [hessian_inner,he,fderiv_comp x C.differentiableAt (hd.comp x hl),
    fderiv_comp x hd hl,lift_derivative,C.fderiv]
  rfl

theorem transverse (x : Plane n) {v : Plane n} (hv : v ≠ 0) (t : ℝ) :
    horizontal o u v ≠ t • lift o u x := by
  intro he
  have ht := horizontal_orthogonal o u v
  rw [he,real_inner_smul_right,height,mul_one] at ht
  rw [ht,zero_smul] at he
  have h := horizontal_inner o u v v
  rw [he,inner_zero_left] at h
  exact hv (inner_self_eq_zero.mp h.symm)

theorem lift_pos (hH : Support H) (x : Plane n) (v : Plane n) (hv : v ≠ 0) :
    0 < ⟪hessian (H ∘ lift o u) x v,v⟫ := by
  rw [lift_hessian o u (fun z hz => (hH.smooth z hz).of_le (by norm_num))]
  exact hH.positive _ (lift_ne o u x) _ (transverse o u x hv)

theorem lift_homogeneous (hF : ∀ z (r : ℝ), 0 < r → F (r • z) = r * F z) (x : Plane n) :
    F (lift o u x) = radius o u x * onSphere F (ψ o u x) := by
  rw [← lift_eq o u x]
  exact hF _ _ (radius_pos o u x)

end Pole

end

end Dar.Forms.Projective
