module

public import Dar.FormCommutator

@[expose] public section

/-!
# Parallel frames to first order

The linear frame curve has zero covariant derivative at the base
point. Differentiating the pullbacks of the form and its covariant
derivative gives the first two covariant derivatives.
-/

open Module
open scoped RealInnerProductSpace

namespace Dar.Forms.Projective

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {k : ℕ} {x : V} {F : V → ℝ} {α : V → Form V k}

def transport (F : V → ℝ) (x v : V) (t : ℝ) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V - t • gamma F x v

theorem transport_zero (F : V → ℝ) (x v : V) :
    transport F x v 0 = .id ℝ V := by simp [transport]

theorem transport_derivative (F : V → ℝ) (x v : V) :
    HasDerivAt (transport F x v) (-gamma F x v) 0 := by
  simpa only [zero_sub,one_smul] using!
    (hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.id ℝ V)).sub
      ((hasDerivAt_id' (0 : ℝ)).smul_const (gamma F x v))

theorem pulled_derivative {a : ℝ → Form V k} {d : Form V k}
    (ha : HasDerivAt a d 0) (F : V → ℝ) (x v : V) :
    HasDerivAt (fun t => (a t).compContinuousLinearMap (transport F x v t))
      (d - action k (a 0) (gamma F x v)) 0 := by
  have h := (ha.hasFDerivAt.continuousAlternatingMapCompContinuousLinearMap
    (transport_derivative F x v).hasFDerivAt).hasDerivAt
  have hid : ContinuousAlternatingMap.compContinuousLinearMapCLM (.id ℝ V) d = d := by
    ext; rfl
  simpa only [transport_zero,_root_.add_apply,hid,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply,one_smul,map_neg,_root_.neg_apply,
    sub_eq_add_neg,action,ContinuousAlternatingMap.fderivCompContinuousLinearMapCLM_apply]
    using h

def valueCurve (F : V → ℝ) (α : V → Form V k) (x v : V) (t : ℝ) : Form V k :=
  (α (x + t • v)).compContinuousLinearMap (transport F x v t)

theorem value_zero (F : V → ℝ) (α : V → Form V k) (x v : V) :
    valueCurve F α x v 0 = α x := by
  rw [valueCurve,transport_zero,zero_smul,add_zero]
  rfl

theorem value_derivative (F : V → ℝ) (hα : DifferentiableAt ℝ α x) (v : V) :
    HasDerivAt (valueCurve F α x v) (covariant (gamma F) α v x) 0 := by
  simpa only [zero_smul,add_zero] using! pulled_derivative (along hα v) F x v

theorem covariant_differentiable (hF : ContDiffAt ℝ 2 F x) (hx : F x ≠ 0)
    (hα : ContDiffAt ℝ 2 α x) (w : V) :
    DifferentiableAt ℝ (covariant (gamma F) α w) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ α) x :=
    (hα.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h₁ := hα.differentiableAt (by simp)
  have hleft := hd.hasFDerivAt.clm_apply (hasFDerivAt_const w x (𝕜 := ℝ))
  have hright := ((action k).hasFDerivAt.comp x h₁.hasFDerivAt).clm_apply
    (gamma_differentiable hF hx w).hasFDerivAt
  exact (hleft.sub hright).differentiableAt

theorem gamma_linear (F : V → ℝ) (x w z : V) (t : ℝ) :
    gamma F x (w - t • z) = gamma F x w - t • gamma F x z := by
  ext u
  simp only [_root_.sub_apply,_root_.smul_apply,gamma_apply,connection,rate,
    map_sub,map_smul,smul_eq_mul]
  module

theorem covariant_linear (F : V → ℝ) (α : V → Form V k) (w z x : V) (t : ℝ) :
    covariant (gamma F) α (w - t • z) x =
    covariant (gamma F) α w x - t • covariant (gamma F) α z x := by
  simp only [covariant,gamma_linear,map_sub,map_smul]
  module

def firstCurve (F : V → ℝ) (α : V → Form V k) (x v w : V) (t : ℝ) : Form V k :=
  (covariant (gamma F) α (transport F x v t w)
    (x + t • v)).compContinuousLinearMap (transport F x v t)

theorem first_zero (F : V → ℝ) (α : V → Form V k) (x v w : V) :
    firstCurve F α x v w 0 = covariant (gamma F) α w x := by
  rw [firstCurve,transport_zero,zero_smul,add_zero]
  rfl

theorem first_derivative (hF : ContDiffAt ℝ 2 F x) (hx : F x ≠ 0)
    (hα : ContDiffAt ℝ 2 α x) (v w : V) :
    HasDerivAt (firstCurve F α x v w) (second (gamma F) α v w x) 0 := by
  have hd (z : V) := along (covariant_differentiable hF hx hα z) v
  have he : HasDerivAt
      (fun t : ℝ => covariant (gamma F) α (transport F x v t w) (x + t • v))
      (fderiv ℝ (covariant (gamma F) α w) x v - covariant (gamma F) α (gamma F x v w) x) 0 := by
    simp only [transport,_root_.sub_apply,_root_.smul_apply,ContinuousLinearMap.id_apply,
      covariant_linear]
    simpa only [zero_smul,one_smul,id_eq,zero_add,add_zero] using!
      (hd w).sub ((hasDerivAt_id' (0 : ℝ)).smul (hd (gamma F x v w)))
  refine (pulled_derivative he F x v).congr_deriv ?_
  rw [transport_zero,ContinuousLinearMap.id_apply,zero_smul,add_zero,second]
  abel

end

end Dar.Forms.Projective
