module

public import Dar.FormSphereEstimate

@[expose] public section

/-!
# Second derivatives of projective transitions

A change of affine section takes the form `g = p / r` with affine
numerator and denominator. The second derivative of the quotient
cancels the two cross terms in the derivative of a homogenized
function `r • (H ∘ g)`.
-/

open Module Filter ContinuousLinearMap
open scoped Topology

namespace Dar.Forms.Projective

noncomputable section

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {x : V} {r : V → ℝ}
  {g : V → V} {B : V → W}

theorem second_along (hB : ContDiffAt ℝ 2 B x) (v w : V) :
    HasDerivAt (fun t : ℝ => fderiv ℝ B (x+t • v) w)
      (fderiv ℝ (fderiv ℝ B) x v w) 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ B) x :=
    (hB.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  simpa using (along hd v).clm_apply (hasDerivAt_const 0 w)

theorem second_smul (hr : ContDiffAt ℝ 2 r x) (hB : ContDiffAt ℝ 2 B x) (v w : V) :
    fderiv ℝ (fderiv ℝ (r • B)) x v w =
      fderiv ℝ r x v • fderiv ℝ B x w + r x • fderiv ℝ (fderiv ℝ B) x v w +
      (fderiv ℝ (fderiv ℝ r) x v w • B x + fderiv ℝ r x w • fderiv ℝ B x v) := by
  have hl := (along (hr.differentiableAt (by simp)) v).smul (second_along hB v w)
  have ht := (second_along hr v w).smul (along (hB.differentiableAt (by simp)) v)
  have h : HasDerivAt (fun t : ℝ => fderiv ℝ (r • B) (x+t • v) w)
      (fderiv ℝ r x v • fderiv ℝ B x w + r x • fderiv ℝ (fderiv ℝ B) x v w +
      (fderiv ℝ (fderiv ℝ r) x v w • B x + fderiv ℝ r x w • fderiv ℝ B x v)) 0 := by
    have h₀ : Tendsto (fun t : ℝ => x+t • v) (𝓝 0) (𝓝 x) := by
      simpa using (line x v).continuousAt.tendsto
    simp only [zero_smul,add_zero] at hl ht
    refine (hl.add ht).congr_deriv (by abel) |>.congr_of_eventuallyEq ?_
    filter_upwards [h₀.eventually (hr.eventually (by simp)),
      h₀.eventually (hB.eventually (by simp))] with t hrt hBt
    rw [fderiv_smul (hrt.differentiableAt (by simp)) (hBt.differentiableAt (by simp))]
    rfl
  exact (second_along (hr.smul hB) v w).unique h

theorem second_comp (hg : ContDiffAt ℝ 2 g x) (hB : ContDiffAt ℝ 2 B (g x)) (v w : V) :
    fderiv ℝ (fderiv ℝ (B ∘ g)) x v w =
      fderiv ℝ B (g x) (fderiv ℝ (fderiv ℝ g) x v w) +
      fderiv ℝ (fderiv ℝ B) (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) := by
  have he : fderiv ℝ (B ∘ g) =ᶠ[𝓝 x]
      fun y => ((fderiv ℝ B ∘ g) y).comp (fderiv ℝ g y) := by
    filter_upwards [hg.eventually (by simp),hg.continuousAt.eventually
      (hB.eventually (by simp))] with y hy h
    exact fderiv_comp y (h.differentiableAt (by simp)) (hy.differentiableAt (by simp))
  have hd : DifferentiableAt ℝ (fderiv ℝ B) (g x) :=
    (hB.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hg' : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [he.fderiv_eq,fderiv_clm_comp (hd.comp x (hg.differentiableAt (by simp))) hg',
    fderiv_comp x hd (hg.differentiableAt (by simp))]
  rfl

/-- A projective map written in homogeneous coordinates near a point. -/
structure Fractional (r : V → ℝ) (g : V → V) (x : V) : Prop where
  positive : 0 < r x
  denominator : ContDiffAt ℝ 2 r x
  regular : ContDiffAt ℝ 2 g x
  affine_denominator : fderiv ℝ (fderiv ℝ r) x = 0
  affine_numerator : fderiv ℝ (fderiv ℝ (r • g)) x = 0

theorem second_affine {p : V → W} (c : W) (L : V →L[ℝ] W)
    (hp : p =ᶠ[𝓝 x] fun y => c + L y) :
    fderiv ℝ (fderiv ℝ p) x = 0 := by
  have he : fderiv ℝ p =ᶠ[𝓝 x] fun _ => L := by
    filter_upwards [eventually_eventually_nhds.mpr hp] with y hy
    change p =ᶠ[𝓝 y] fun z => c + L z at hy
    exact hy.fderiv_eq.trans (L.hasFDerivAt.const_add c).fderiv
  exact he.fderiv_eq.trans (hasFDerivAt_const L x).fderiv

theorem fractional_of_affine {c : ℝ} {d : V} {T : V →L[ℝ] V} {L : V →L[ℝ] ℝ}
    (hx : 0 < r x) (hr : r =ᶠ[𝓝 x] fun y => c + L y)
    (hp : r • g =ᶠ[𝓝 x] fun y => d + T y) : Fractional r g x := by
  have hd : ContDiffAt ℝ 2 r x :=
    (contDiffAt_const.add L.contDiff.contDiffAt).congr_of_eventuallyEq hr
  have he : g =ᶠ[𝓝 x] fun y => (r y)⁻¹ • (d + T y) := by
    filter_upwards [hp,hd.continuousAt.eventually_ne hx.ne'] with y h hy
    rw [← h]
    exact (inv_smul_smul₀ hy (g y)).symm
  exact ⟨hx,hd,((hd.inv hx.ne').smul (contDiffAt_const.add
    T.contDiff.contDiffAt)).congr_of_eventuallyEq he,
    second_affine c L hr,second_affine d T hp⟩

namespace Fractional

theorem cancellation (h : Fractional r g x) (v w : V) :
    fderiv ℝ r x v • fderiv ℝ g x w +
      r x • fderiv ℝ (fderiv ℝ g) x v w + fderiv ℝ r x w • fderiv ℝ g x v = 0 := by
  have he := second_smul h.denominator h.regular v w
  rw [h.affine_numerator,h.affine_denominator] at he
  simpa using he.symm

theorem hessian_transform (h : Fractional r g x)
    (hB : ContDiffAt ℝ 2 B (g x)) (v w : V) :
    fderiv ℝ (fderiv ℝ (r • (B ∘ g))) x v w =
      r x • fderiv ℝ (fderiv ℝ B) (g x) (fderiv ℝ g x v) (fderiv ℝ g x w) := by
  rw [second_smul h.denominator (hB.comp x h.regular),h.affine_denominator,
    second_comp h.regular hB,fderiv_comp x (hB.differentiableAt (by simp))
      (h.regular.differentiableAt (by simp))]
  have hz := congrArg (fderiv ℝ B (g x)) (h.cancellation v w)
  simp only [map_add,map_smul,map_zero] at hz
  simp only [_root_.zero_apply,zero_smul,zero_add,comp_apply,smul_add]
  rw [← add_assoc,add_right_comm,hz,zero_add]

end Fractional

end

end Dar.Forms.Projective
