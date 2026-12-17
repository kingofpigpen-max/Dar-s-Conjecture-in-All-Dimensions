module

public import Dar.FormMirrorPair

@[expose] public section

/-!
# A uniform commutator bound for every patch
-/

open Module Metric Filter TauCeti Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

open Vanishing

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {n k : ℕ} [Fact (finrank ℝ W = n+1+1)]
  {o : Orientation ℝ W (Fin (n+1+1))} {H Z : W → ℝ} {t p : ℝ} {e : Plane n}
  {A : Opens (RadialSphere W)} (U : ChartCover o (Z-H) (H + p • (Z-H)) t e)
  (hH : Support H) (hZ : Support Z) (hs : SmoothAway H) (hz : SmoothAway Z)
  (ht : 0 < t) (hA : ∀ u, 0 < onSphere (Z-H) u → u ∈ A) (hp : p ∈ Icc (0 : ℝ) 1)
  (φ : ContDiffBump (0 : Plane n))

local notation "X" => integralSpace o k hH hZ hp ht
local notation "S" => exactCutoffs (n := n) k hH hZ ht hA
local notation "Y" => testSpace o hH hZ hp ht S
local notation "F" => Z-H
local notation "B" => H + p • (Z-H)

open Halfspace

namespace ChartCover

variable (i : U.family) {r : ℝ} (hr : 0 < r)
local notation "T" => testAdjoint hH hZ ht hA hp o k
local notation "G" => tests o H Z p t S

variable [NeZero n] (hg : ∀ u, onSphere (Z-H) u = t → GoodLevel o H Z p u)

private theorem estimate_norm {M N C D a x y z b : ℝ}
    (hM : 0 ≤ M) (hN : 0 < N) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hb : 0 ≤ b)
    (hm : x ≤ M * a) (hn : y^2 + z^2 ≤ N * b^2) :
    C * y * x + D * x * z ≤ (C+D) * M * Real.sqrt N * a * b := by
  have hp : y^2 + z^2 ≤ (Real.sqrt N * b)^2 := by
    rw [mul_pow,Real.sq_sqrt hN.le]
    exact hn
  have hy' := (sq_le_sq₀ hy (by positivity : 0 ≤ Real.sqrt N * b)).mp
    ((le_add_of_nonneg_right (sq_nonneg z)).trans hp)
  have hz' := (sq_le_sq₀ hz (by positivity : 0 ≤ Real.sqrt N * b)).mp
    ((le_add_of_nonneg_left (sq_nonneg y)).trans hp)
  refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hy' hC) hm hx (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left hm hD) hz' hz (by positivity))).trans_eq ?_
  ring

omit [NeZero n] in
include hs hz in
theorem input_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a : sections W n k,
      ‖i.val.readField (k+1) a‖ ≤ M * ‖(X).embed a‖ := by
  obtain ⟨D⟩ := U.extensions_exists hH hZ hs hz ht hp k
  refine ⟨‖D.R i‖,norm_nonneg (D.R i),fun a => ?_⟩
  exact (congrArg norm (D.read i a).symm).trans_le ((D.R i).le_opNorm ((X).embed a))

set_option maxHeartbeats 1000000 in
omit [NeZero n] in
include hs hz hp in
theorem test_bound :
    ∃ N : ℝ, 0 < N ∧ ∀ y : G,
      ‖i.val.readField k y.val.1.1‖^2 + ‖i.val.readField (k+2) y.val.1.2‖^2 ≤
        N * ‖(Y).embed y‖^2 := by
  have hx := i.val.A.chart_test_bound (k := k) i.val.C.compact i.val.C.inside hH hZ hs hz ht hp S
  refine ⟨hx.choose,hx.choose_spec.1,fun y => ?_⟩
  exact (hx.choose_spec.2 y).trans_eq (congrArg (hx.choose * ·) ((Y).action y).symm)

private theorem estimate_general {L V P : Type*} [NormedAddCommGroup L] [NormedAddCommGroup V]
    [NormedAddCommGroup P] {α β : Type*}
    (f : α → L) (g : β → V) (i : β → P)
    (j : α → ℝ) (l : β → ℝ)
    (w : ∀ r : ℝ, 0 < r → β → β → α → ℝ)
    (hj : ∀ a, 0 ≤ j a) (hl : ∀ y, 0 ≤ l y)
    (hm : ∃ M : ℝ, 0 ≤ M ∧ ∀ a, ‖f a‖ ≤ M * j a)
    (hn : ∃ N : ℝ, 0 < N ∧ ∀ y, ‖g y‖^2 + ‖i y‖^2 ≤ N * l y ^ 2)
    (hc : ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ r hr y, ∃ z, ∀ a,
      |w r hr y z a| ≤ C * ‖g y‖ * ‖f a‖ + D * ‖f a‖ * ‖i y‖) :
    ∃ C : ℝ, ∀ r hr y, ∃ z, ∀ a, |w r hr y z a| ≤ C * j a * l y := by
  obtain ⟨M,hM,h⟩ := hm
  obtain ⟨N,hN,h'⟩ := hn
  obtain ⟨C,D,hC,hD,h₀⟩ := hc
  refine ⟨(C+D) * M * Real.sqrt N,fun r hr y => ?_⟩
  obtain ⟨z,h₁⟩ := h₀ r hr y
  exact ⟨z,fun a => (h₁ a).trans (estimate_norm hM hN hC hD (hj a) (norm_nonneg (f a))
    (norm_nonneg (g y)) (norm_nonneg (i y)) (hl y) (h a) (h' y))⟩

set_option maxHeartbeats 1800000 in
include hs hz hg in
theorem estimate (he : e = LocalChart.coordsBasis n 0) :
    U.Estimate hH hZ ht hA hp φ k i := by
  exact estimate_general (fun a : sections W n k => i.val.readField (k+1) a)
    (fun y : G => i.val.readField k y.val.1.1) (fun y => i.val.readField (k+2) y.val.1.2)
    (fun a => ‖(X).embed a‖) (fun y => ‖(Y).embed y‖)
    (fun r hr y z a => ⟪(X).embed (U.patch φ i k r hr a),T y⟫ - ⟪(X).embed a,T z⟫)
    (fun a => norm_nonneg ((X).embed a)) (fun y => norm_nonneg ((Y).embed y))
    (U.input_bound (k := k) hH hZ hs hz ht hp i)
    (U.test_bound (k := k) hH hZ hs hz ht hA hp i)
    (U.local_bound (k := k) hH hZ hs hz ht hA hp φ i hg he)

end ChartCover

end

end Dar.Forms.Projective.Pole
