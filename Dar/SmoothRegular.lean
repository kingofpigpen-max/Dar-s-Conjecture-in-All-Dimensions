module

public import Dar.LocalComparison
public import Dar.GenericOrigin

@[expose] public section

/-!
# Regular support levels by translation

At a critical zero the exposed points agree. Excluding all such
differences simultaneously is possible by the null displacement lemma.
-/

open Metric Set MeasureTheory ConvexBody Filter Topology Module TauCeti
open scoped RealInnerProductSpace Manifold Pointwise ContDiff
namespace Dar.Boundary.Smoothing
open Competitor Forms.Projective Forms.Projective.Pole

variable {n : ℕ} [Fact (finrank ℝ (E (n+1+1)) = n+1+1)]
  (o : Orientation ℝ (E (n+1+1)) (Fin (n+1+1)))
  {H Z : ConvexBody (E (n+1+1))} {F : E (n+1+1) → ℝ}
  {u : U (n+1+1)}

include o in
private theorem tangent_zero (hF : Defining F) (h₀ : onSphere F u = 0)
    (hc : mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere F) u = 0)
    (v : E (n+1+1)) (hv : ⟪u.val,v⟫ = 0) : fderiv ℝ F u.val v = 0 := by
  have hψ := (ψ_smooth o u 0).mdifferentiableAt (by norm_num)
  have hf := (hF.onSphere_smooth (n := n) (ψ o u 0)).mdifferentiableAt (by norm_num)
  have hz : fderiv ℝ (onSphere F ∘ ψ o u) 0 = 0 := by
    have hm := mfderiv_comp _ hf hψ
    rw [mfderiv_eq_fderiv,ψ_zero,hc] at hm
    exact hm
  have he : F ∘ lift o u = (Pole.radius o u) * (onSphere F ∘ ψ o u) :=
    funext (lift_homogeneous o u hF.homogeneous)
  have hd : DifferentiableAt ℝ (onSphere F ∘ ψ o u) 0 :=
    mdifferentiableAt_iff_differentiableAt.mp (hf.comp _ hψ)
  have hl : fderiv ℝ (F ∘ lift o u) 0 = 0 := by
    rw [he,fderiv_mul ((radius_smooth o u).differentiable (by simp) _) hd,
      hz,Function.comp_apply,ψ_zero,h₀,zero_smul,smul_zero,zero_add]
  obtain ⟨a,rfl⟩ := horizontal_surj o u hv
  rw [lift_first o u hF.smooth,show lift o u 0 = u.val by rw [lift,map_zero,add_zero]] at hl
  exact DFunLike.congr_fun hl a

include o in
theorem critical_contact (hH : H.IsC2Plus) (hZ : Z.IsC2Plus)
    (h₀ : onSphere (Z.innerSupportFun-H.innerSupportFun) u = 0)
    (hc : mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere (Z.innerSupportFun-H.innerSupportFun)) u = 0) :
    ∃ x : E (n+1+1), (u,x) ∈ bundle H ∧ (u,x) ∈ bundle Z := by
  have hF : Defining (Z.innerSupportFun-H.innerSupportFun) := by
    constructor
    · intro x hx
      have ho := isClosed_singleton.isOpen_compl.mem_nhds hx
      exact ((isC2Plus_iff.mp hZ).1.contDiffAt ho).sub ((isC2Plus_iff.mp hH).1.contDiffAt ho)
    · intro x r hr
      simp only [Pi.sub_apply,innerSupportFun_smul_of_nonneg _ _ hr.le,mul_sub]
  obtain h₁ := SmoothSummand.supporting hH u
  obtain h₂ := SmoothSummand.supporting hZ u
  let d := SmoothSummand.point Z u.val - SmoothSummand.point H u.val
  have hd : ⟪u.val,d⟫ = 0 := by
    rw [real_inner_comm]
    unfold d
    rw [inner_sub_left,h₁.2,h₂.2]
    exact h₀
  have h := tangent_zero o hF h₀ hc d hd
  have ho := isClosed_singleton.isOpen_compl.mem_nhds (ne_zero_of_mem_unit_sphere u)
  rw [fderiv_sub (((isC2Plus_iff.mp hZ).1.contDiffAt ho).differentiableAt (by norm_num))
    (((isC2Plus_iff.mp hH).1.contDiffAt ho).differentiableAt (by norm_num)),
    _root_.sub_apply,← inner_gradient_left,← inner_gradient_left,
    ← inner_sub_left] at h
  have he : SmoothSummand.point Z u.val = SmoothSummand.point H u.val :=
    sub_eq_zero.mp (inner_self_eq_zero.mp (show ⟪d,d⟫ = 0 from h))
  exact ⟨_,h₁,he ▸ h₂⟩

omit [Fact (finrank ℝ (E (n+1+1)) = n+1+1)] in
theorem translated_smooth {m : ℕ} {B : ConvexBody (E m)} (h : SmoothAway B.innerSupportFun)
    (a : E m) : SmoothAway (a +ᵥ B).innerSupportFun := by
  rw [show (a +ᵥ B).innerSupportFun = fun x => ⟪a,x⟫ + B.innerSupportFun x
    from funext (innerSupportFun_vadd a B)]
  exact fun x hx => (contDiffAt_const.inner ℝ contDiffAt_id).add (h x hx)

include o in
theorem regular_translation (H : ConvexBody (E (n+1+1))) (hZ : Z.IsC2Plus)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : E (n+1+1), ‖a‖ < ε ∧ ((a +ᵥ H).IsC2Plus →
      ∀ u, onSphere (Z.innerSupportFun-(a +ᵥ H).innerSupportFun) u = 0 →
        mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere (Z.innerSupportFun-(a +ᵥ H).innerSupportFun)) u ≠ 0) := by
  have hns := mt measure_mono (not_le.mpr ((measure_ball_pos volume (0 : E (n+1+1)) hε).trans_eq'
    (exceptional_measure_zero Z H).symm))
  obtain ⟨a,ha,hna⟩ := Set.not_subset.mp hns
  refine ⟨a,mem_ball_zero_iff.mp ha,?_⟩
  intro hH u h₀ h
  obtain ⟨x,hx,hx'⟩ := critical_contact o hH hZ h₀ h
  obtain ⟨y,hy,rfl⟩ := hx.1
  have hm : ⟪a+y,u.val⟫ = (a +ᵥ H).innerSupportFun u.val := hx.2
  rw [innerSupportFun_vadd,inner_add_left] at hm
  exact hna ⟨u,a+y,y,hx'.1,hy,hx'.2,add_left_cancel hm,(add_sub_cancel_right a y).symm⟩

end Dar.Boundary.Smoothing
