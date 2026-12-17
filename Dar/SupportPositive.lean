module

public import Dar.SupportSmoothing

@[expose] public section

/-!
# Parallel bodies with strictly positive radii of curvature
-/

open Set Metric ConvexBody Filter Topology
open scoped ContDiff Pointwise RealInnerProductSpace
namespace Dar.Boundary.Smoothing
open Competitor Forms.Projective Forms.Projective.Pole

variable {n : ℕ} {K Y : ConvexBody (E n)} {s : ℝ}

theorem full_hessian {f : E n → ℝ} {x : E n} (hf : ContDiffAt ℝ 2 f x) (v w : E n) :
    ⟪fderiv ℝ (gradient f) x v,w⟫ = fderiv ℝ (fderiv ℝ f) x v w := by
  let T := (InnerProductSpace.toDual ℝ (E n)).toContinuousLinearEquiv
  have he : fderiv ℝ (gradient f) x =
      T.symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x) :=
    (T.symm.toContinuousLinearMap.hasFDerivAt.comp x
      ((hf.fderiv_right le_rfl).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  rw [he,ContinuousLinearMap.comp_apply]
  exact congrArg (fun g : StrongDual ℝ (E n) => g w) (T.apply_symm_apply _)

theorem parallel_smooth (h : SmoothAway Y.innerSupportFun) (hs : 0 < s) :
    SmoothAway (Y+s • unitBall n).innerSupportFun := by
  have he : (Y+s • unitBall n).innerSupportFun = fun x => Y.innerSupportFun x + s*‖x‖ := by
    ext x
    rw [innerSupportFun_add,innerSupportFun_smul hs.le,innerSupportFun_unitBall]
  rw [he]
  intro x hx
  exact (h x hx).add (contDiffAt_const.mul (contDiffAt_id.norm ℝ hx))

theorem parallel_positive (h : SmoothAway Y.innerSupportFun) (hs : 0 < s) :
    (Y+s • unitBall n).IsC2Plus := by
  have he : s • unitBall n = ConvexBody.closedBall (0:E n) s hs.le := by
    apply SetLike.coe_injective
    rw [coe_smul,coe_unitBall,coe_closedBall,_root_.smul_closedBall' hs.ne',
      smul_zero,Real.norm_of_nonneg hs.le,mul_one]
  rw [he]
  exact IsC2Plus.add_closedBall_of_contDiffOn
    (fun x hx => ((h _ hx).of_le (by simp)).contDiffWithinAt) _ hs

theorem positive_support (hk : K.IsC2Plus) (h : SmoothAway K.innerSupportFun) :
    Support K.innerSupportFun := by
  have hom := fun (x : E n) (c : ℝ) (hc : 0 ≤ c) => K.innerSupportFun_smul_of_nonneg x hc
  refine ⟨fun x hx => (h x hx).of_le (by simp),fun x c hc => hom x c hc.le,?_⟩
  intro x hx v hv
  rw [← full_hessian ((h x hx).of_le (by simp))]
  have hr := norm_pos_iff.mpr hx
  let u : U n := ⟨‖x‖⁻¹ • x,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hr.ne'])⟩
  have hu := ne_zero_of_mem_unit_sphere u
  let w : (ℝ ∙ u.val)ᗮ := (ℝ ∙ u.val)ᗮ.orthogonalProjectionOnto v
  have hd : w.val = v - ⟪u.val,v⟫ • u.val := by
    rw [show w.val = (ℝ ∙ u.val)ᗮ.starProjection v from rfl,
      Submodule.starProjection_orthogonal_val,Submodule.starProjection_unit_singleton
        ℝ (mem_sphere_zero_iff_norm.mp u.property)]
  have hw : w ≠ 0 := by
    intro hz
    apply hv (⟪u.val,v⟫ * ‖x‖⁻¹)
    rw [mul_smul]
    exact sub_eq_zero.mp (hd.symm.trans (congrArg Subtype.val hz))
  have hh := isC2Plus_iff.mp hk
  have hq := hh.2 u w hw
  rw [hd,map_sub,map_smul,fderiv_gradient_self hh.1 hom hu,smul_zero,sub_zero,inner_sub_right,
    real_inner_smul_right,real_inner_comm u.val _] at hq
  have h₀ : ⟪u.val,fderiv ℝ (gradient K.innerSupportFun) u.val v⟫ = 0 :=
    SmoothSummand.radius_tangent hk u v
  rw [h₀,mul_zero,sub_zero] at hq
  have he : ‖x‖ • u.val = x := smul_inv_smul₀ hr.ne' _
  rw [← he,fderiv_gradient_smul_of_pos hh.1 hom hu hr,smul_apply,real_inner_smul_left]
  exact mul_pos (inv_pos.mpr hr) hq

theorem approximation (Y : ConvexBody (E n)) (hs : 0 < s) :
    ∃ Z : ℕ → ConvexBody (E n), Tendsto Z atTop (𝓝 Y) ∧
      ∀ i, SmoothAway (Z i).innerSupportFun ∧ SmoothAway (Z i+s • unitBall n).innerSupportFun ∧
        (Z i+s • unitBall n).IsC2Plus ∧ Support (Z i+s • unitBall n).innerSupportFun := by
  obtain ⟨r,_,hr,ht⟩ := exists_seq_strictAnti_tendsto' (show (0:ℝ) < 1 from one_pos)
  choose Z hZ hd using fun i => exists_smooth Y (hr i).1
  refine ⟨Z,?_,fun i => ⟨hZ i,parallel_smooth (hZ i) hs,parallel_positive (hZ i) hs,
    positive_support (parallel_positive (hZ i) hs) (parallel_smooth (hZ i) hs)⟩⟩
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun i => (hd i).le) ht)

end Dar.Boundary.Smoothing
