module

public import Dar.GibbsWindow

@[expose] public section

/-!
# Uniform control of the gradient on the deformed segments

The supporting inequality at a short step in the negative gradient
direction converts small excess into a bound on the slope. The
estimate does not require strict convexity.
-/

open Set Filter Metric Topology
open scoped RealInnerProductSpace NNReal

namespace Dar.Gibbs
open Competitor

namespace Potential

variable {n : ℕ} {F : E n → ℝ} {x y u : E n} {h : ℝ} (H : Potential F)
include H

theorem gap_controls_gradient {L : ℝ≥0} (hl : LipschitzWith L (gradient F))
    {d : ℝ} (hd : 0 < d) (hL : (L : ℝ) * d ≤ 1/2)
    (hu : ∀ z, F y-⟪u,y⟫ ≤ F z-⟪u,z⟫) (x : E n) :
    d / 2 * ‖gradient F x-u‖^2 ≤ F x-⟪u,x⟫-(F y-⟪u,y⟫) := by
  let w := gradient F x-u
  let z := x-d • w
  have he : x-z = d • w := sub_sub_cancel _ _
  have ha := hl.dist_le_mul x z
  rw [dist_eq_norm,dist_eq_norm,he,norm_smul,Real.norm_of_nonneg hd.le,← mul_assoc] at ha
  have hb := (real_inner_le_norm (gradient F x-gradient F z) w).trans
    (mul_le_mul_of_nonneg_right (ha.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _)))
      (norm_nonneg _))
  have hw : ‖w‖^2 / 2 ≤ ⟪gradient F z-u,w⟫ := by
    rw [inner_sub_left] at hb ⊢
    have hh : ⟪gradient F x,w⟫ - ⟪u,w⟫ = ‖w‖^2 := by
      rw [← inner_sub_left]
      exact real_inner_self_eq_norm_sq _
    nlinarith only [hb,hh]
  have hc := supporting H.convex H.diff z x
  have hi : ⟪gradient F z-u,x-z⟫ ≤ F x-⟪u,x⟫-(F y-⟪u,y⟫) := by
    rw [inner_sub_left,inner_sub_right u]
    linarith only [hc,hu z]
  rw [he,real_inner_smul_right] at hi
  refine le_trans ?_ hi
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hw hd.le

theorem uniform_slope {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h ∈ Ioc 0 h₀, ∀ u y x : E n,
      (∀ z, F y-⟪u,y⟫ ≤ F z-⟪u,z⟫) → excess F h u y x ≤ height n →
      dist (gradient F x) u < ε := by
  obtain ⟨L,hl⟩ := H.lip
  let d := (1/2:ℝ) / (L+1:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hL : (L:ℝ) * d ≤ 1/2 := by
    rw [show d = (1/2:ℝ)/(L+1:ℝ) from rfl,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have hc := height_pos n
  refine ⟨(d/2*ε^2/2) / height n,by positivity,?_⟩
  intro h hh u y x hu hx
  have ha := H.gap_controls_gradient hl hd hL hu x
  have hb := (div_le_iff₀ hh.1).mp hx
  have he := (le_div_iff₀ hc).mp hh.2
  rw [dist_eq_norm]
  by_contra! hn
  have hh' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hn 2) (by positivity : 0 ≤ d/2)
  linarith only [ha,hb,he,hh',show 0 < d/2*ε^2 by positivity]

end Potential
end Dar.Gibbs
