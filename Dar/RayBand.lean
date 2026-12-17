module

public import Dar.RayLift
public import Dar.AnnulusFormula

@[expose] public section

/-!
# Integrating a constant extension on rays
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Metric exteriorPower
open scoped RealInnerProductSpace Pointwise NNReal Manifold Topology

namespace Dar.Boundary.Smoothing
open Competitor Vanishing

noncomputable section

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {x : E n}
  {r s t : ℝ} {Γ v : E n → E n} {M : ℝ≥0}

variable {a b R : ℝ} {g : E n → ℝ}

def onBand (K : ConvexBody (E n)) (a b : ℝ) (g : E n → ℝ) : E n → ℝ :=
  (gaugeBand K a b).indicator (g ∘ Boundary.radial K)

omit [NeZero n] in
theorem measurable_band (hi : (0:E n) ∈ interior (K : Set (E n))) (a b : ℝ) :
    MeasurableSet (gaugeBand K a b) :=
  measurableSet_Icc.preimage (continuous_gauge K.convex (mem_interior_iff_mem_nhds.mp hi)).measurable

omit [NeZero n] in
theorem onBand_measurable (hi : (0:E n) ∈ interior (K : Set (E n))) (a b : ℝ)
    (hg : Measurable g) : Measurable (onBand K a b g) :=
  (hg.comp (radial_measurable hi)).indicator (measurable_band hi a b)

theorem height_le_norm (K : ConvexBody (E n)) (x : E n) :
    ⟪(normal K x).val,x⟫ ≤ ‖x‖ := by
  simpa only [mem_sphere_zero_iff_norm.mp (normal K x).property,one_mul] using
    real_inner_le_norm (normal K x).val x

theorem band_integral (hn : 2 ≤ n) (hi : (0:E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) (ha : 0 < a) (hb : a ≤ b)
    (hK : (K : Set (E n)) ⊆ closedBall 0 R)
    (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x) (hg₁ : Integrable g (surf K)) :
    Integrable (onBand K a b g) ∧
      (∫ y, onBand K a b g y) ≤ (b-a)*(R*b^(n-1)) * ∫ x, g x ∂surf K := by
  let : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  let : IsFiniteMeasure (surf K) := surf_finite hn ⟨0,hi⟩
  have hint : IntegrableOn (g ∘ Boundary.radial K) (gaugeBand K a b) := by
    rw [gauge_integrable_iff hn hi hs he ha hb (hg.comp (radial_measurable hi))]
    apply (hg₁.comp_fst _).congr
    filter_upwards [RadialParameter.base_ae K a b] with p hp
    simp only [Function.comp_apply,radial_smul _ _ (ha.trans_le hp.2.1),radial_fixed hi hp.1]
  refine ⟨(integrable_indicator_iff (measurable_band hi a b)).mpr hint,?_⟩
  rw [onBand,integral_indicator (measurable_band hi a b),
    (gauge_integral hn hi hs he ha hb hint).2,← integral_const_mul]
  apply integral_mono_of_nonneg _ (hg₁.const_mul _)
  · filter_upwards [ae_frontier K] with x hx
    refine le_trans (b := ∫ _ in Icc a b, R*b^(n-1)*g x) ?_ ?_
    · apply integral_mono_of_nonneg _ (integrable_const _)
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have ht' := ha.trans_le ht.1
        rw [Function.comp_apply,radial_smul _ _ ht',radial_fixed hi hx]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (height_le_norm K x |>.trans
          (mem_closedBall_zero_iff.mp (hK (K.isClosed.frontier_subset hx))))
          (pow_le_pow_left₀ ht'.le ht.2 _) (by positivity)
          (le_trans (norm_nonneg _) (mem_closedBall_zero_iff.mp
            (hK (K.isClosed.frontier_subset hx))))) (hg₀ x)
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact mul_nonneg (mul_nonneg (normal_inner_pos hi hx).le
          (pow_nonneg (ha.trans_le ht.1).le _)) (hg₀ _)
    · rw [setIntegral_const,Real.volume_real_Icc_of_le hb,smul_eq_mul]
      exact le_of_eq (mul_assoc _ _ _).symm
  · filter_upwards [ae_frontier K] with x hx
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg (mul_nonneg (normal_inner_pos hi hx).le
      (pow_nonneg (ha.trans_le ht.1).le _)) (hg₀ _)

end
end Dar.Boundary.Smoothing
