module

public import Dar.IntersectionTransfer

@[expose] public section

/-!
# A homotopy on the strict level

Every positive combination of the normal to the rounded intersection
and its image under the transfer still belongs, after normalization,
to the strict level. One support point works on the whole arc.
-/

open MeasureTheory Set ConvexBody Filter Topology Metric
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary.Intersection
open Competitor

variable {n : ℕ} {K L C Y : ConvexBody (E n)} {t r β : ℝ} {x y z o : E n} {u v : U n}

variable {b : ℝ}

theorem Match.join (m : Match K L C o β u v x y b) (ho : o ∈ interior (C : Set (E n)))
    (hβ : 1 ≤ β) (a d : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d) (hp : 0 < a+d) :
    ∃ w : U n, 0 < gap K C o β w ∧ ∃ c : ℝ, 0 < c ∧
      a • u.val + d • v.val = c • w.val := by
  let p := a • u.val + d • v.val
  have hs : 0 < slack o x y β p := by
    have he : slack o x y β p = a * slack o x y β u.val + d * slack o x y β v.val := by
      simp only [slack,p,inner_add_right,real_inner_smul_right]
      ring
    rw [he]
    rcases ha.eq_or_lt with h|h
    · rw [← h,zero_mul,zero_add]
      exact mul_pos (by linarith) (m.strict_second ho hβ)
    · exact add_pos_of_pos_of_nonneg (mul_pos h m.strict)
        (mul_nonneg hd (m.strict_second ho hβ).le)
  have hn : 0 < ‖p‖ := norm_pos_iff.mpr fun e => by simp [e,slack] at hs
  let w : U n := ⟨‖p‖⁻¹ • p,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne'])⟩
  have hw : (w,x) ∈ bundle C := by
    refine ⟨m.first.1,le_antisymm (C.inner_le_innerSupportFun _ m.first.1) ?_⟩
    apply innerSupportFun_le_iff.mpr
    intro z hz
    have hg {u : U n} (hu : (u,x) ∈ bundle C) : ⟪z,u.val⟫ ≤ ⟪x,u.val⟫ :=
      (C.inner_le_innerSupportFun _ hz).trans_eq hu.2.symm
    change ⟪z,‖p‖⁻¹ • p⟫ ≤ ⟪x,‖p‖⁻¹ • p⟫
    simp only [real_inner_smul_right,p,inner_add_right]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hg m.first) ha)
      (mul_le_mul_of_nonneg_left (hg m.second) hd)) (inv_nonneg.mpr hn.le)
  refine ⟨w,lt_of_lt_of_le ?_ (slack_le hw m.witness.1),‖p‖,hn,?_⟩
  · change 0 < slack o x y β (‖p‖⁻¹ • p)
    rw [slack,real_inner_smul_right,real_inner_smul_right,mul_left_comm (β-1),
      ← mul_sub]
    exact mul_pos (inv_pos.mpr hn) hs
  · exact (smul_inv_smul₀ hn.ne' p).symm

end Dar.Boundary.Intersection
