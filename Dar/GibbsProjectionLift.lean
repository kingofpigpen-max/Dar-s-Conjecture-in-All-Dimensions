module

public import Dar.GibbsFrame
public import Dar.GibbsAngular

@[expose] public section

/-!
# Lifting the angular projection through a singular square root

The identity S x = u / a gives a preimage of the normal under
the positive square root. Subtracting this component avoids any
invertibility assumption on the tangential Hessian.
-/

open Set Metric MeasureTheory Filter Module TauCeti exteriorPower ConvexBody
open scoped RealInnerProductSpace Pointwise NNReal ContDiff

namespace Dar.Gibbs
open Competitor Boundary

noncomputable section

variable {n k : ℕ}

theorem lift_projection {S : E n →L[ℝ] E n} (hp : S.IsPositive)
    {L R : ℝ} (hl : ‖S‖ ≤ L) (u : U n) (x : E n)
    (ha : 0 < ⟪u.val,x⟫) (hR : ⟪u.val,x⟫ ≤ R)
    (hx : S x = ⟪u.val,x⟫⁻¹ • u.val) :
    ∃ D : E n →ₗ[ℝ] E n, (∀ v, angular u (root S v) = root S (D v)) ∧
      ∀ i : powersetCard (Fin n) k,
        ‖ιMulti ℝ k (D ∘ tuple i)‖^2 ≤ ((1 + Real.sqrt L * R)^k)^2 := by
  let a := ⟪u.val,x⟫
  let w := a • root S x
  let p := (innerSL ℝ u.val).comp (root S)
  let D := ContinuousLinearMap.id ℝ (E n) - p.smulRight w
  have hL := (norm_nonneg _).trans hl
  have hw : root S w = u.val := by
    have he : root S (root S x) = S x := DFunLike.congr_fun (root_sq hp) x
    rw [show w = a • root S x from rfl,map_smul,he,hx,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  have he (v : E n) : D v = v - ⟪u.val,root S v⟫ • w := rfl
  refine ⟨D.toLinearMap,fun v => ?_,fun i => ?_⟩
  · change angular u (root S v) = root S (D v)
    rw [angular_apply,he,map_sub,map_smul,hw]
  have hx' : ‖root S x‖^2 = 1 := by
    rw [root_norm hp,hx,real_inner_smul_left,inv_mul_cancel₀ ha.ne']
  have hw' : ‖w‖ ≤ R := by
    rw [show w = a • root S x from rfl,norm_smul_of_nonneg ha.le]
    exact (mul_le_of_le_one_right ha.le (le_of_sq_le_sq (by simpa using hx'.le)
      zero_le_one)).trans hR
  have hp' : 0 < R := ha.trans_le hR
  have hd : ‖D.toLinearMap.toContinuousLinearMap‖ ≤ 1 + Real.sqrt L * R := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖D v‖ ≤ _
    have h₁ : ‖root S v‖ ≤ Real.sqrt L * ‖v‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt hL]
      exact root_bound hp hl v
    have h₂ : ‖⟪u.val,root S v⟫‖ ≤ Real.sqrt L * ‖v‖ :=
      (norm_inner_le_norm _ _).trans (by rw [norm_eq_of_mem_sphere,one_mul]; exact h₁)
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,add_mul,one_mul,mul_right_comm (Real.sqrt L) R]
    exact add_le_add le_rfl (mul_le_mul h₂ hw' (norm_nonneg _) (by positivity))
  have hv := pow_le_pow_left₀ (norm_nonneg (exteriorPower.map k D.toLinearMap).toContinuousLinearMap)
    (Wedge.norm_map_le hd k) 2
  have hb := blade_op_bound D (tuple i)
  rw [tuple_unit,one_pow,mul_one] at hb
  exact hb.trans hv

end
end Dar.Gibbs
