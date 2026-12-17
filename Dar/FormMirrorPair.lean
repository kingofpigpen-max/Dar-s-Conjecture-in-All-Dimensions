module

public import Dar.FormMirrorTest

@[expose] public section

/-!
# The two consecutive degrees in the graph estimate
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

private theorem combine {a b f g i j : ℝ} (ha : a = i + j) (hb : b = -f-g) :
    a - b = (f+i)+(j+g) := by rw [ha,hb]; ring

set_option maxHeartbeats 800000 in
include hg in
theorem pair_identity {a b : sections W n k} {v : G}
    (hv : (b,v) ∈ domain o S H Z p t) (y z : G) :
    ⟪(X).embed b,T y⟫ - ⟪(X).embed a,T z⟫ =
      (fieldIntegral o F B t z.val.2.1 a + fieldIntegral o F B t y.val.1.1 v.val.1.1) +
      (fieldIntegral o F B t v.val.1.2 y.val.1.2 + fieldIntegral o F B t a z.val.2.2) := by
  have hb : ⟪(X).embed b,T y⟫ = testPair o S v y :=
    (operator_parts o S hH hZ hp ht hg hv y).symm.trans (test_inner o hH hZ hp ht S v y)
  have ha : ⟪(X).embed a,T z⟫ =
      -fieldIntegral o F B t a z.val.2.1 - fieldIntegral o F B t a z.val.2.2 := by
    change ⟪(X).embed a,-(X).embed z.val.2.1 - (X).embed z.val.2.2⟫ = _
    rw [inner_sub_right,inner_neg_right]
    exact congrArg₂ (· - ·) (congrArg Neg.neg (fieldIntegral_inner o ht hH hZ hp a z.val.2.1))
      (fieldIntegral_inner o ht hH hZ hp a z.val.2.2)
  have hf := hH.difference hZ
  have hj := hH.segment hZ hp
  exact combine (hb.trans (congrArg₂ (· + ·)
    (fieldIntegral_symm o hf hj ht v.val.1.1 y.val.1.1) rfl))
    (ha.trans (congrArg₂ (· - ·)
      (congrArg Neg.neg (fieldIntegral_symm o hf hj ht a z.val.2.1)) rfl))

set_option maxHeartbeats 2200000 in
include hs hz hg in
theorem local_bound (he : e = LocalChart.coordsBasis n 0) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ r hr (y : G), ∃ z : G, ∀ a : sections W n k,
      |⟪(X).embed (U.patch φ i k r hr a),T y⟫ - ⟪(X).embed a,T z⟫| ≤
        C * ‖i.val.readField _ y.val.1.1‖ * ‖i.val.readField (k+1) a‖ +
        D * ‖i.val.readField (k+1) a‖ * ‖i.val.readField _ y.val.1.2‖ := by
  have hf := hH.difference hZ
  have hb := hH.segment hZ hp
  have hm := hs.difference hz
  have hn := hs.segment hz p
  have hx := fun v hv => regular_of_good o hH hZ (hg v hv)
  have hc (z) (_ : z ∈ i.val.A.D.target) : ContDiffAt ℝ ∞ i.val.C.θ z :=
    i.val.C.smooth.contDiffAt
  obtain ⟨C,hC,h₁⟩ := i.val.graph_estimate hf hb ht (U.inputWeight i) φ hm hn
    (U.smooth_inputWeight i) i.val.C.θ hc hx he k
  obtain ⟨D,hD,h₂⟩ := i.val.graph_estimate hf hb ht i.val.C.θ φ hm hn
    hc (U.inputWeight i) (U.smooth_inputWeight i) hx he (k+1)
  refine ⟨C,D,hC,hD,fun r hr y => ?_⟩
  obtain ⟨z,hz₁,hz₂⟩ := U.dual_test hH hZ hs hz ht hA hp φ i hr y
  refine ⟨z,fun a => ?_⟩
  let f := i.val.readField (k+1) (U.weight i (k+1) a)
  obtain ⟨v,hv⟩ := i.val.piece_domain φ hr hH hZ hs hz ht hA hp f
  have ha := i.val.prepared_piece φ hr f
  have hw := U.scaled_input i (a : fields W n (k+1))
  have hj : IsTest o H Z p t S z.val := z.prop
  have h₁' := h₁ r hr y.val.1.1 a (U.scaled_dual i _) hw hz₁ ha
    hj.lower hv.2.1
  have h₂' := h₂ r hr a y.val.1.2 hw (U.scaled_dual i _) ha hz₂
    hv.2.2 hj.upper
  exact (congrArg abs (pair_identity hH hZ ht hA hp hg (a := a) (b := U.patch φ i k r hr a)
    hv y z)).trans_le ((abs_add_le _ _).trans (add_le_add h₁' h₂'))

end ChartCover

end

end Dar.Forms.Projective.Pole
