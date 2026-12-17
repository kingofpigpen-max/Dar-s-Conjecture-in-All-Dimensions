module

public import Dar.FormTransitionJets

@[expose] public section

/-!
# The connection under a change of projective chart

The inhomogeneous term in the change of connection cancels the
derivative of the Jacobian in the pulled-back alternating form.
-/

open Module Filter ContinuousLinearMap ContinuousAlternatingMap
open scoped Topology

namespace Dar.Forms

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {x : V} {k : ℕ} {F G r : V → ℝ} {g : V → V} {α β : V → Form V k}

theorem action_after_pull (φ : Form V k) (A B : V →L[ℝ] V) :
    action k (φ.compContinuousLinearMap A) B =
      φ.fderivCompContinuousLinearMap A (A.comp B) := by
  ext z
  rw [action_apply,fderivCompContinuousLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg φ (funext fun j => ?_)
  by_cases h : j = i
  · subst j; simp
  · simp [Function.update_of_ne h]

theorem pull_after_action (φ : Form V k) (A B : V →L[ℝ] V) :
    (action k φ B).compContinuousLinearMap A =
      φ.fderivCompContinuousLinearMap A (B.comp A) := by
  ext z
  rw [compContinuousLinearMap_apply,action_apply,fderivCompContinuousLinearMap_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg φ (funext fun j => ?_)
  by_cases h : j = i
  · subst j; simp
  · simp [Function.update_of_ne h]

namespace Projective.Fractional

theorem rate_transform (h : Fractional r g x)
    (hF : DifferentiableAt ℝ F (g x)) (hx : F (g x) ≠ 0)
    (hG : G =ᶠ[𝓝 x] r • (F ∘ g)) (v : V) :
    rate G x v = rate F (g x) (fderiv ℝ g x v) + fderiv ℝ r x v / r x := by
  have hr := h.denominator.differentiableAt (by simp)
  have hg := h.regular.differentiableAt (by simp)
  rw [rate,hG.self_of_nhds,hG.fderiv_eq,fderiv_smul hr (hF.comp x hg),
    fderiv_comp x hF hg]
  change (r x * fderiv ℝ F (g x) (fderiv ℝ g x v) +
    fderiv ℝ r x v * F (g x)) / (r x * F (g x)) = _
  rw [rate]
  have hr' := h.positive.ne'
  field_simp

theorem connection_transform (h : Fractional r g x)
    (hF : DifferentiableAt ℝ F (g x)) (hx : F (g x) ≠ 0)
    (hG : G =ᶠ[𝓝 x] r • (F ∘ g)) (v : V) :
    (fderiv ℝ g x).comp (gamma G x v) =
      (gamma F (g x) (fderiv ℝ g x v)).comp (fderiv ℝ g x) +
        fderiv ℝ (fderiv ℝ g) x v := by
  ext w
  have he : fderiv ℝ (fderiv ℝ g) x v w =
      -((fderiv ℝ r x v / r x) • fderiv ℝ g x w + (fderiv ℝ r x w / r x) • fderiv ℝ g x v) := by
    apply smul_right_injective V h.positive.ne'
    dsimp only
    rw [smul_neg,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ h.positive.ne',
      mul_div_cancel₀ _ h.positive.ne']
    have hc := h.cancellation v w
    exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc,add_comm (r x • _)]; exact hc)
  simp only [comp_apply,_root_.add_apply,gamma_apply,connection,map_neg,map_add,map_smul,
    h.rate_transform hF hx hG,he]
  module

theorem covariant_transform (h : Fractional r g x)
    (hF : DifferentiableAt ℝ F (g x)) (hx : F (g x) ≠ 0)
    (hG : G =ᶠ[𝓝 x] r • (F ∘ g)) (hα : DifferentiableAt ℝ α (g x))
    (hβ : β =ᶠ[𝓝 x] fun y => (α (g y)).compContinuousLinearMap (fderiv ℝ g y))
    (v : V) :
    covariant (gamma G) β v x =
      (covariant (gamma F) α (fderiv ℝ g x v) (g x)).compContinuousLinearMap (fderiv ℝ g x) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (h.regular.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hg := h.regular.differentiableAt (by simp)
  have he := fderiv_continuousAlternatingMapCompContinuousLinearMap (hα.comp x hg) hd
  rw [fderiv_comp x hα hg] at he
  simp only [Function.comp_apply] at he
  rw [covariant,covariant,hβ.fderiv_eq,he,hβ.self_of_nhds,
    _root_.add_apply,comp_apply,comp_apply,comp_apply,compContinuousLinearMapCLM_apply,
    action_after_pull,h.connection_transform hF hx hG,map_add]
  have hs (a d : Form V k) (A : V →L[ℝ] V) :
      (a - d).compContinuousLinearMap A = a.compContinuousLinearMap A -
        d.compContinuousLinearMap A := by ext; rfl
  rw [hs,pull_after_action]
  abel

end Projective.Fractional

end

end Dar.Forms
