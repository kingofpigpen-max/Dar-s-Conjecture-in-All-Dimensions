module

public import Dar.FormProjective

@[expose] public section

/-!
# Induced connection on alternating forms

The endomorphism on covariant tensors is the derivative of pullback.
In a commutator the summands which change two distinct arguments
cancel in pairs. This gives the curvature formula in every degree.
-/

open Module ContinuousAlternatingMap
open scoped RealInnerProductSpace

namespace Dar.Forms

noncomputable section

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

def action (k : ℕ) :
    Form V k →L[ℝ] (V →L[ℝ] V) →L[ℝ] Form V k :=
  fderivCompContinuousLinearMapCLM ℝ (.id ℝ V)

theorem action_apply (α : Form V k) (A : V →L[ℝ] V) (z : Fin k → V) :
    action k α A z = ∑ i, α (Function.update z i (A (z i))) := by
  rw [action,fderivCompContinuousLinearMapCLM_apply,fderivCompContinuousLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg α (funext fun j => ?_)
  by_cases he : j = i
  · subst j; simp
  · simp [Function.update_of_ne he]

theorem action_commutator (α : Form V k) (A B : V →L[ℝ] V) :
    action k (action k α B) A - action k (action k α A) B = action k α (B.comp A - A.comp B) := by
  rw [map_sub]
  ext z
  change action k (action k α B) A z - action k (action k α A) B z =
    action k α (B.comp A) z - action k α (A.comp B) z
  simp only [action_apply,ContinuousLinearMap.comp_apply]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Function.update_of_ne hji,Function.update_of_ne (Ne.symm hji),
      Function.update_comm (Ne.symm hji),sub_self]
  · simp

variable (Γ : V → V → V →L[ℝ] V) (α : V → Form V k)

def covariant (v x : V) : Form V k :=
  fderiv ℝ α x v - action k (α x) (Γ x v)

def second (v w x : V) : Form V k :=
  fderiv ℝ (covariant Γ α w) x v - action k (covariant Γ α w x) (Γ x v) -
    covariant Γ α (Γ x v w) x

def curvatureMap (v w x : V) : V →L[ℝ] V :=
  fderiv ℝ (fun a => Γ a w) x v - fderiv ℝ (fun a => Γ a v) x w +
    (Γ x v).comp (Γ x w) - (Γ x w).comp (Γ x v)

variable {x : V}

theorem covariant_derivative (v w : V) (hα : ContDiffAt ℝ 2 α x)
    (hΓ : DifferentiableAt ℝ (fun a => Γ a w) x) :
    fderiv ℝ (covariant Γ α w) x v =
      fderiv ℝ (fderiv ℝ α) x v w -
        (action k (fderiv ℝ α x v) (Γ x w) +
          action k (α x) (fderiv ℝ (fun a => Γ a w) x v)) := by
  have h₂ : DifferentiableAt ℝ (fderiv ℝ α) x :=
    (hα.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h₁ := hα.differentiableAt (by simp)
  have hleft := h₂.hasFDerivAt.clm_apply (hasFDerivAt_const w x (𝕜 := ℝ))
  have hright := ((action k).hasFDerivAt.comp x h₁.hasFDerivAt).clm_apply hΓ.hasFDerivAt
  unfold covariant
  erw [(hleft.sub hright).fderiv]
  simp [add_comm]

theorem second_commutator (v w : V) (hα : ContDiffAt ℝ 2 α x)
    (hΓ : ∀ a, DifferentiableAt ℝ (fun y => Γ y a) x)
    (ht : Γ x v w = Γ x w v) :
    second Γ α v w x - second Γ α w v x = -action k (α x) (curvatureMap Γ v w x) := by
  unfold second
  rw [covariant_derivative Γ α v w hα (hΓ w),covariant_derivative Γ α w v hα (hΓ v),
    hα.isSymmSndFDerivAt (by simp) v w,ht]
  simp only [covariant,curvatureMap,map_sub,map_add,_root_.sub_apply]
  have hc := action_commutator (α x) (Γ x v) (Γ x w)
  rw [map_sub] at hc
  linear_combination (norm := abel) hc

end General

end

end Dar.Forms
