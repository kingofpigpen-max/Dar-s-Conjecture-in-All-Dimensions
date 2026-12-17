module

public import Dar.GibbsCovariance
public import Dar.GibbsDepth

@[expose] public section

/-!
# The normalized depth of a Gibbs distribution
-/

open Module Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace Dar.Gibbs
open Competitor

theorem depth {n : ℕ} [NeZero n] {F : E n → ℝ} {h c : ℝ}
    (hF : Continuous F) (hh : 0 < h) (hc : 0 < c)
    (hl : ∀ x, c * ‖x‖^2 ≤ F x) (hC : ConvexOn ℝ univ F) (u y : E n)
    (hy : ∀ x, F y - ⟪u,y⟫ ≤ F x - ⟪u,x⟫) :
    Depth (prob F h u) (fun x => (F x-⟪u,x⟫-(F y-⟪u,y⟫))/h) (center F h u) y
      (root (covariance F h u)) := by
  have hp := covariance_pos hF hh hc hl u
  refine ⟨?_,by fun_prop,fun x => div_nonneg (sub_nonneg.mpr (hy x)) hh.le,
    by simp,?_,prob_pos hF hh hc hl u y,prob_integral hF hh hc hl u,
    centered_linear hF hh hc hl u,?_,centered_linear_integrable hF hh hc hl u,
    square_integrable hF hh hc hl u,root_pos hp,
    root_invertible hp (covariance_invertible hF hh hc hl u)⟩
  · have hl' := (innerSL ℝ u).toLinearMap.concaveOn (convex_univ (𝕜 := ℝ))
    have hs := ((hC.sub hl').sub (concaveOn_const (F y-⟪u,y⟫) convex_univ)).smul
      (inv_nonneg.mpr hh.le)
    simp only [div_eq_inv_mul]
    exact hs
  · intro x
    rw [prob,prob,mass,mass,mul_assoc,← Real.exp_add]
    congr 2
    ring
  · intro v
    rw [root_norm hp,covariance_square hF hh hc hl]

end Dar.Gibbs
