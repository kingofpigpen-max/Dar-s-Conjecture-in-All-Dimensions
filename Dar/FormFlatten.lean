module

public import Dar.FormHalfspace
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

/-!
# Straightening a regular boundary with its chosen transverse field

The last coordinate of the chart is the defining function. Correct
the tangential projection by a multiple of this function so that
the transverse field is sent to the fixed axis along the boundary.
-/

open Module Set Filter Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace Dar.Forms.Halfspace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {e x : E} {P : E →L[ℝ] E} {f : E → ℝ} {N : E → E}

def correction (e : E) (P : E →L[ℝ] E) (f : E → ℝ) (N : E → E) (x : E) : E :=
  e - (fderiv ℝ f x (N x))⁻¹ • P (N x)

def flatten (e : E) (P : E →L[ℝ] E) (f : E → ℝ) (N : E → E) (x : E) : E :=
  P x + f x • correction e P f N x

theorem flatten_height (he : ‖e‖ = 1) (hP : ∀ v, ⟪e,P v⟫ = 0)
    (f : E → ℝ) (N : E → E) (x : E) :
    ⟪e,flatten e P f N x⟫ = f x := by
  simp [flatten,correction,inner_add_right,inner_sub_right,real_inner_smul_right,hP,he]

theorem correction_smooth (e : E) (P : E →L[ℝ] E) (hf : ContDiffAt ℝ ∞ f x)
    (hN : ContDiffAt ℝ ∞ N x) (ht : fderiv ℝ f x (N x) ≠ 0) :
    ContDiffAt ℝ ∞ (correction e P f N) x := by
  have hd := hf.fderiv_right (m := ∞) (by simp)
  exact contDiffAt_const.sub (((hd.clm_apply hN).inv ht).smul
    (P.contDiff.contDiffAt.comp x hN))

theorem flatten_smooth (e : E) (P : E →L[ℝ] E) (hf : ContDiffAt ℝ ∞ f x)
    (hN : ContDiffAt ℝ ∞ N x) (ht : fderiv ℝ f x (N x) ≠ 0) :
    ContDiffAt ℝ ∞ (flatten e P f N) x :=
  P.contDiff.contDiffAt.add (hf.smul (correction_smooth e P hf hN ht))

theorem flatten_boundary (e : E) (P : E →L[ℝ] E) (hf : ContDiffAt ℝ ∞ f x)
    (hN : ContDiffAt ℝ ∞ N x) (ht : fderiv ℝ f x (N x) ≠ 0) (hx : f x = 0) (v : E) :
    fderiv ℝ (flatten e P f N) x v = P v + fderiv ℝ f x v • correction e P f N x := by
  have hd := (correction_smooth e P hf hN ht).differentiableAt (by simp)
  have hf' := hf.differentiableAt (by simp)
  change fderiv ℝ ((⇑P) + f • correction e P f N) x v = _
  rw [fderiv_add P.differentiableAt (hf'.smul hd),fderiv_smul hf' hd,
    hx,zero_smul,zero_add,P.fderiv,_root_.add_apply,ContinuousLinearMap.smulRight_apply]

theorem flatten_normal (e : E) (P : E →L[ℝ] E) (hf : ContDiffAt ℝ ∞ f x)
    (hN : ContDiffAt ℝ ∞ N x) (ht : fderiv ℝ f x (N x) ≠ 0) (hx : f x = 0) :
    fderiv ℝ (flatten e P f N) x (N x) = fderiv ℝ f x (N x) • e := by
  rw [flatten_boundary e P hf hN ht hx,correction,smul_sub,smul_inv_smul₀ ht]
  abel

theorem flatten_injective (he : ‖e‖ = 1) (hP : ∀ v, ⟪e,P v⟫ = 0)
    (hf : ContDiffAt ℝ ∞ f x) (hN : ContDiffAt ℝ ∞ N x) (ht : fderiv ℝ f x (N x) ≠ 0)
    (hx : f x = 0) (hk : ∀ v, P v = 0 → ∃ c : ℝ, v = c • N x) :
    Function.Injective (fderiv ℝ (flatten e P f N) x) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  rw [flatten_boundary e P hf hN ht hx] at hv
  have ho := congrArg (fun w => ⟪e,w⟫) hv
  have hd : fderiv ℝ f x v = 0 := by
    simpa [correction,inner_add_right,inner_sub_right,real_inner_smul_right,hP,
      real_inner_self_eq_norm_sq,he] using ho
  rw [hd,zero_smul,add_zero] at hv
  obtain ⟨c,rfl⟩ := hk v hv
  rw [map_smul,smul_eq_mul] at hd
  rw [(mul_eq_zero.mp hd).resolve_right ht,zero_smul]

theorem transverse_projection (he : ‖e‖ = 1) {v : E} (hv : v ≠ 0) :
    ∃ P : E →L[ℝ] E, (∀ z, ⟪e,P z⟫ = 0) ∧ ∀ z, P z = 0 → ∃ c : ℝ, z = c • v := by
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = ‖e‖ := by
    unfold w
    rw [he,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let R := (ℝ ∙ (w-e))ᗮ.reflection
  have hr : R w = e := reflection_sub hw
  let L := R.toContinuousLinearEquiv.toContinuousLinearMap
  let P := L - ((innerSL ℝ e).comp L).smulRight e
  have hp (z : E) : P z = R z - ⟪e,R z⟫ • e := rfl
  refine ⟨P,fun z => ?_,fun z hz => ?_⟩
  · rw [hp,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,mul_one,
      sub_self]
  · rw [hp,sub_eq_zero] at hz
    refine ⟨⟪e,R z⟫ * ‖v‖⁻¹,R.injective ?_⟩
    rw [mul_smul,map_smul,show ‖v‖⁻¹ • v = w from rfl,hr]
    exact hz

end

end Dar.Forms.Halfspace
