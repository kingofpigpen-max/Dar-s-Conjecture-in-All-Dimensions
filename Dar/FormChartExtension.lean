module

public import Dar.FormChartInput
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section

/-!
# Chart restriction on the completed energy space

The bound for pullback factors through the null space of the
global integral. Extension from the dense image gives a bounded
linear map to the local L² space on any compact subchart.
-/

open Module Metric Filter TauCeti Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms

noncomputable section

theorem EnergySpace.exists_restriction {A Y : Type*} [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {Q : A → ℝ}
    (X : EnergySpace A Q) (L : A →ₗ[ℝ] Y)
    (h : ∃ C, 0 < C ∧ ∀ a, ‖L a‖^2 ≤ C * Q a) :
    ∃ R : X.Space →L[ℝ] Y, ∀ a, R (X.embed a) = L a := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨L.extendOfNorm X.embed,LinearMap.extendOfNorm_eq X.dense ⟨Real.sqrt C,?_⟩⟩
  intro a
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt hC.le,X.action]
  exact h a

namespace Projective.Pole.Fitted

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {n k : ℕ} [Fact (finrank ℝ W = n+1+1)]
  {o : Orientation ℝ W (Fin (n+1+1))} {u : sphere (0 : W) 1}
  {H Z : W → ℝ} {t p : ℝ} {e : Plane n}
  (A : Fitted o u (Z-H) (H + p • (Z-H)) t e) {K : Set (Plane n)}
  (hK : IsCompact K) (hi : K ⊆ A.D.target)
  (hH : Support H) (hZ : Support Z) (hs : SmoothAway H) (hz : SmoothAway Z)
  (ht : 0 < t) (hp : p ∈ Icc (0 : ℝ) 1)

set_option maxHeartbeats 600000 in
include hs hz in
theorem chart_restriction (k : ℕ) :
    let X := integralSpace o k hH hZ hp ht
    ∃ R : X.Space →L[ℝ] Lp (Form (Plane n) (k+1)) 2 (A.localMeasure K),
      ∀ a : sections W n k, R (X.embed a) = A.restrictField hK hi (k+1) a := by
  intro X
  obtain ⟨C,hC,h⟩ := A.restriction_bound hK hi (hH.difference hZ) (hH.segment hZ hp)
    (hs.difference hz) (hs.segment hz p) ht (k+1)
  refine X.exists_restriction (A.restrictField hK hi (k+1)) ⟨C,hC,fun a => ?_⟩
  change ‖A.restrictField hK hi (k+1) a‖^2 ≤ C * actionIntegral o H Z t a.val p
  rw [← fieldIntegral_self o ht hH hZ]
  exact h a

set_option maxHeartbeats 650000 in
include hH hZ ht hp hs hz in
theorem chart_test_bound (S : Submodule ℝ (sections W n k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : tests o H Z p t S,
      ‖A.restrictField hK hi k y.val.1.1‖^2 + ‖A.restrictField hK hi (k+2) y.val.1.2‖^2 ≤
        C * testPair o S y y := by
  have hf := hH.difference hZ
  have hb := hH.segment hZ hp
  obtain ⟨C,hC,h⟩ := A.restriction_bound hK hi hf hb (hs.difference hz) (hs.segment hz p) ht k
  obtain ⟨D,_,h'⟩ := A.restriction_bound hK hi hf hb (hs.difference hz) (hs.segment hz p) ht (k+2)
  refine ⟨max C D,hC.trans_le (le_max_left _ _),fun y => ?_⟩
  rw [testPair,mul_add]
  exact add_le_add ((h y.val.1.1).trans (mul_le_mul_of_nonneg_right (le_max_left C D)
    (fieldIntegral_nn o hf hb ht y.val.1.1))) ((h' y.val.1.2).trans (mul_le_mul_of_nonneg_right
      (le_max_right C D) (fieldIntegral_nn o hf hb ht y.val.1.2)))

end Projective.Pole.Fitted

end

end Dar.Forms
