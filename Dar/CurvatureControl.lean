module

public import Dar.CurvatureEnergy

@[expose] public section

/-!
# Transfer to the entire second boundary

The first inequality for the conditional measures and the summand
bound for the enlarged sum give a common constant in all degrees
below n−1. This constant may depend on the pair.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Boundary.RegularPair
open Competitor Perturbed

variable {n k : ℕ} [NeZero n] {w ε C : ℝ} {K₀ L₀ A B : ConvexBody (E n)}
  {s t γ : ℝ} {o : E n} {S : Set (U n)} {ω : U n → Blade n k}
  {P : RegularPair w ε K₀ L₀}

structure ControlsLeft (P : RegularPair w ε K₀ L₀) (C : ℝ)
    (A B : ConvexBody (E n)) (k : ℕ) : Prop where
  positive : 0 < C
  bound : ∀ S : Set (U n), MeasurableSet S → ∀ x : Blade n k,
    (∫ z in Prod.fst ⁻¹' S, ⟪curvature B k z.2 x,x⟫ ∂joint P.L) ≤
      C * (∫ z in Prod.fst ⁻¹' S, ⟪curvature A k z.2 x,x⟫ ∂joint P.K)

theorem curvature_control (P : RegularPair w ε K₀ L₀) (hn : 2 ≤ n)
    (hw : 1/2 < w) (hw' : w < 1) (hε : 0 < ε) (hlower : SumLower n w)
    (hs : 0 < s) (he : P.K = A+s • unitBall n)
    (ht : 0 < t) (hf : P.L = B+t • unitBall n) :
    ∃ C : ℝ, 0 < C ∧ ∀ k < n-1, P.ControlsLeft C A B k := by
  have hn' : 0 < n := by omega
  have ha := P.alpha_pos hw hε.le
  have hk := (pow_pos (v_pos P.minimum.toNormalized.left) n).trans_eq (v_pow hn' _)
  have hi := interior_Z_sum P.originK P.originL ε
  have hz := (pow_pos (v_pos ⟨0,hi⟩) n).trans_eq (v_pow hn' _)
  let C := volume.real (Z ε (P.K+P.L) : Set (E n)) *
    (P.alpha / volume.real (P.K : Set (E n)))
  have hc : 0 < C := mul_pos hz (div_pos ha hk)
  refine ⟨C,hc,fun k hk' => ⟨hc,?_⟩⟩
  let : Nonempty (U n × E n) := P.nonemptyIndex.map P.label
  have := joint_finite hn ⟨0,P.originK⟩
  have := joint_finite hn ⟨0,P.originL⟩
  have := joint_finite hn ⟨0,hi⟩
  let η := (joint P.K).map Prod.fst + (joint P.L).map Prod.fst +
    (joint (Z ε (P.K+P.L))).map Prod.fst
  have hK : (joint P.K).map Prod.fst ≪ η :=
    Measure.absolutelyContinuous_of_le (Measure.le_add_right (Measure.le_add_right le_rfl))
  have hL : (joint P.L).map Prod.fst ≪ η :=
    Measure.absolutelyContinuous_of_le (Measure.le_add_right (Measure.le_add_left le_rfl))
  have hZ : (joint (Z ε (P.K+P.L))).map Prod.fst ≪ η :=
    Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hiA : Integrable (fun z => curvature A k z.2) (joint P.K) := by
    have hi := P.originK
    rw [he] at hi ⊢
    exact integrable_curvature_joint hn hs ⟨0,hi⟩ k
  have hiB : Integrable (fun z => curvature B k z.2) (joint P.L) := by
    have hi := P.originL
    rw [hf] at hi ⊢
    exact integrable_curvature_joint hn ht ⟨0,hi⟩ k
  have hσ : 0 < σ ε (P.K+P.L) := by
    cases n with
    | zero => omega
    | succ j => exact mul_pos (sq_pos_of_pos hε) (width_pos (by omega) P.minimum.toNormalized)
  obtain ⟨X,hx⟩ := Over.exists_density (W := CurvatureOp n k) measurable_fst hK hiA
  obtain ⟨Y,hy⟩ := Over.exists_density (W := CurvatureOp n k) measurable_fst hL hiB
  obtain ⟨H,hh⟩ := Over.exists_density (W := CurvatureOp n k) measurable_fst hZ
    (integrable_curvature_joint hn hσ ⟨0,hi⟩ k)
  have hu := P.curvature_first hn hw hw' hε hs he ht hf hx hy hh
  have hl := hlower ⟨0,P.originK⟩ ⟨0,P.originL⟩ hs he ht hf hσ
    (P.controls hn hw hw' hε hs he ht hf) hK hL hZ (k := k) (r := n-1-k)
    (by omega) (by omega) hx hy hh
  intro S hS x
  rw [← (hy.test x).sets S hS,← (hx.test x).sets S hS,← integral_const_mul]
  apply integral_mono_ae (hy.test x).target.integrableOn
    ((hx.test x).target.integrableOn.const_mul C)
  apply ae_restrict_of_ae
  filter_upwards [hl,hu] with u hl' hu'
  refine (hl' x).1.trans ?_
  change _ ≤ C * ⟪X u x,x⟫
  unfold C
  rw [mul_assoc,← inv_mul_le_iff₀ hz]
  exact (hu' x).1

theorem ControlsLeft.weighted (h : P.ControlsLeft C A B k) (hn : 2 ≤ n)
    (hs : 0 < s) (he : P.K = A+s • unitBall n) (ht : 0 < t) (hf : P.L = B+t • unitBall n)
    (hS : MeasurableSet S) {q : U n → ℝ}
    (hq : StronglyMeasurable (S.domRestrict q)) (hq' : ∃ a : ℝ, ∀ u ∈ S, ‖q u‖ ≤ a)
    (hq₀ : ∀ u ∈ S, 0 ≤ q u) (hω : StronglyMeasurable (S.domRestrict ω))
    (hω' : ∃ a : ℝ, ∀ u ∈ S, ‖ω u‖ ≤ a) :
    (∫ z in Prod.fst ⁻¹' S, q z.1 * ⟪curvature B k z.2 (ω z.1),ω z.1⟫ ∂joint P.L) ≤
      C * ∫ z in Prod.fst ⁻¹' S, q z.1 * ⟪curvature A k z.2 (ω z.1),ω z.1⟫ ∂joint P.K := by
  let : Nonempty (U n × E n) := P.nonemptyIndex.map P.label
  have := joint_finite hn ⟨0,P.originK⟩
  have := joint_finite hn ⟨0,P.originL⟩
  have ha : Integrable (fun z => curvature A k z.2) (joint P.K) := by
    have hi := P.originK
    rw [he] at hi ⊢
    exact integrable_curvature_joint hn hs ⟨0,hi⟩ k
  have hb : Integrable (fun z => curvature B k z.2) (joint P.L) := by
    have hi := P.originL
    rw [hf] at hi ⊢
    exact integrable_curvature_joint hn ht ⟨0,hi⟩ k
  rw [← inv_mul_le_iff₀ h.positive]
  exact Over.bounded_test (V := Blade n k) measurable_fst ha hb
    (fun s hs x => (inv_mul_le_iff₀ h.positive).mpr (h.bound s hs x)) hS hq hq' hq₀ hω hω'

theorem ControlsLeft.energy (h : P.ControlsLeft C A B k) (hn : 2 ≤ n)
    (hs : 0 < s) (he : P.K = A+s • unitBall n) (ht : 0 < t) (hf : P.L = B+t • unitBall n)
    (hS : MeasurableSet S) (hsub : S ⊆ P.level o γ)
    (hω : StronglyMeasurable (S.domRestrict ω)) (hω' : ∃ a : ℝ, ∀ u ∈ S, ‖ω u‖ ≤ a) :
    (∫ z in Prod.fst ⁻¹' S, (P.levelGap o γ z.1)^(k+1) *
      ⟪curvature B k z.2 (ω z.1),ω z.1⟫ ∂joint P.L) ≤
      C * ∫ z in Prod.fst ⁻¹' S, (P.levelGap o γ z.1)^(k+1) *
        ⟪curvature A k z.2 (ω z.1),ω z.1⟫ ∂joint P.K := by
  have hc : Continuous (fun u => (P.levelGap o γ u)^(k+1)) :=
    (P.continuous_levelGap o γ).pow _
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact h.weighted hn hs he ht hf hS (q := fun u => (P.levelGap o γ u)^(k+1))
    (hc.stronglyMeasurable.comp_measurable measurable_subtype_coe)
    ⟨M,fun u _ => hM u (mem_univ _)⟩
    (fun _ hu => pow_nonneg (levelGap_pos.mpr (hsub hu)).le _) hω hω'

theorem ControlsLeft.compact_energy (h : P.ControlsLeft C A B k) (hn : 2 ≤ n)
    (hs : 0 < s) (he : P.K = A+s • unitBall n) (ht : 0 < t) (hf : P.L = B+t • unitBall n)
    (hS : IsCompact S) (hsub : S ⊆ P.level o γ) (hω : ContinuousOn ω S) :
    (∫ z in Prod.fst ⁻¹' S, (P.levelGap o γ z.1)^(k+1) *
      ⟪curvature B k z.2 (ω z.1),ω z.1⟫ ∂joint P.L) ≤
      C * ∫ z in Prod.fst ⁻¹' S, (P.levelGap o γ z.1)^(k+1) *
        ⟪curvature A k z.2 (ω z.1),ω z.1⟫ ∂joint P.K :=
  h.energy hn hs he ht hf hS.measurableSet hsub
    (continuousOn_iff_continuous_domRestrict.mp hω).stronglyMeasurable
    (hS.exists_bound_of_continuousOn hω)

end Dar.Boundary.RegularPair
