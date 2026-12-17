module

public import Dar.GibbsMoment

@[expose] public section

/-!
# Centering and positivity of the covariance

Every nonzero linear projection has strictly positive variance since
the tilted density is positive throughout the ambient space.
-/

open Module Set Filter Topology Metric MeasureTheory InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace Dar.Gibbs
open Competitor

variable {n : ℕ} [NeZero n] {F : E n → ℝ} {h c : ℝ}
    (hF : Continuous F) (hh : 0 < h) (hc : 0 < c)
    (hl : ∀ x, c * ‖x‖^2 ≤ F x)

include hF hh hc hl

theorem centered_integral (u a : E n) :
    (∫ x, prob F h u x • (x-a)) = center F h u - a := by
  simp only [smul_sub]
  rw [integral_sub (prob_integrable_smul hF hh hc hl (Growth.id n) u)
    ((prob_integrable hF hh hc hl u).smul_const a),
    integral_smul_const,prob_integral hF hh hc hl,one_smul,center]

theorem centered_linear (u v : E n) :
    (∫ x, prob F h u x * ⟪x-center F h u,v⟫) = 0 := by
  have hs := integral_inner (𝕜 := ℝ) (prob_integrable_smul hF hh hc hl
    (Growth.sub_const (center F h u)) u) v
  simp only [real_inner_smul_right,centered_integral hF hh hc hl,sub_self,inner_zero_right] at hs
  simpa only [real_inner_comm v] using hs

theorem centered_linear_integrable (u v : E n) :
    Integrable (fun x => prob F h u x * ⟪x-center F h u,v⟫) := by
  simpa only [real_inner_smul_left] using (prob_integrable_smul hF hh hc hl
    (Growth.sub_const (center F h u)) u).inner_const (𝕜 := ℝ) v

theorem cov_integrable (u a : E n) :
    Integrable (fun x => prob F h u x • rankOne ℝ (x-a) (x-a)) :=
  prob_integrable_smul hF hh hc hl ((Growth.sub_const a).rank (Growth.sub_const a)) u

theorem cov_inner (u a v w : E n) :
    ⟪(∫ x, prob F h u x • rankOne ℝ (x-a) (x-a)) v,w⟫ =
      ∫ x, prob F h u x * (⟪x-a,v⟫ * ⟪x-a,w⟫) := by
  have hi := cov_integrable hF hh hc hl u a
  have ht : Integrable (fun x => (prob F h u x • rankOne ℝ (x-a) (x-a)) v) :=
    (ContinuousLinearMap.apply ℝ (E n) v).integrable_comp hi
  rw [ContinuousLinearMap.integral_apply hi,real_inner_comm,← integral_inner ht w]
  apply integral_congr_ae
  filter_upwards with x
  rw [_root_.smul_apply,rankOne_apply,real_inner_smul_right,real_inner_smul_right,real_inner_comm (x-a) w]

theorem covariance_inner (u v w : E n) :
    ⟪covariance F h u v,w⟫ =
      ∫ x, prob F h u x * (⟪x-center F h u,v⟫ * ⟪x-center F h u,w⟫) :=
  cov_inner hF hh hc hl u (center F h u) v w

theorem covariance_square (u v : E n) :
    ⟪covariance F h u v,v⟫ =
      ∫ x, prob F h u x * ⟪x-center F h u,v⟫^2 := by
  simp only [covariance_inner hF hh hc hl,sq]

theorem square_integrable (u v : E n) :
    Integrable (fun x => prob F h u x * ⟪x-center F h u,v⟫^2) := by
  have ht := (ContinuousLinearMap.apply ℝ (E n) v).integrable_comp
    (cov_integrable hF hh hc hl u (center F h u))
  refine (ht.inner_const (𝕜 := ℝ) v).congr (Eventually.of_forall fun x => ?_)
  change ⟪(prob F h u x • rankOne ℝ (x-center F h u) (x-center F h u)) v,v⟫ = _
  simp only [_root_.smul_apply,rankOne_apply,real_inner_smul_left,sq]

theorem covariance_pos (u : E n) : (covariance F h u).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff _).mpr ⟨?_,fun v => ?_⟩
  · intro v w
    change ⟪covariance F h u v,w⟫ = ⟪v,covariance F h u w⟫
    rw [real_inner_comm (covariance F h u w),covariance_inner hF hh hc hl,
      covariance_inner hF hh hc hl]
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [mul_comm ⟪x-center F h u,v⟫])
  · rw [covariance_square hF hh hc hl]
    exact integral_nonneg (fun x => mul_nonneg (prob_pos hF hh hc hl u x).le (sq_nonneg _))

theorem covariance_invertible (u : E n) : (covariance F h u).IsInvertible := by
  have hk : LinearMap.ker (covariance F h u).toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change covariance F h u v = 0 at hv
    by_contra hn
    have ht : 0 < ⟪covariance F h u v,v⟫ := by
      rw [covariance_square hF hh hc hl]
      apply integral_pos_of_integrable_nonneg_ne_zero (x := v+center F h u) _
        (square_integrable hF hh hc hl u v)
        (fun x => mul_nonneg (prob_pos hF hh hc hl u x).le (sq_nonneg _))
      · rw [add_sub_cancel_right,real_inner_self_eq_norm_sq]
        exact (mul_pos (prob_pos hF hh hc hl _ _)
          (sq_pos_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hn)))).ne'
      exact (prob_cont hF h u).mul (by fun_prop)
    rw [hv,inner_zero_left] at ht
    exact lt_irrefl _ ht
  have hs := LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk)
  exact ⟨ContinuousLinearEquiv.ofBijective _ hk (LinearMap.range_eq_top.mpr hs),rfl⟩

end Dar.Gibbs
