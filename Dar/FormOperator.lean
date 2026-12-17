module

public import Dar.FormOperatorAdjoint

@[expose] public section

/-!
# The spherical first-order system

The graph is the image of the smooth domain in the product of the
two Hilbert completions. Choosing representatives of embedded tests
defines the formal adjoint, whose pairings are independent of the
choice by integration by parts. The only analytic input still
required for graph approximation is a regularization of this system.
-/

open Module Metric Filter TauCeti Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms

noncomputable section

namespace EnergySpace

variable {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  {Q : A → ℝ} {P : B → ℝ} (X : EnergySpace A Q) (R : EnergySpace B P)

open Classical in
def represent (y : R.Space) : B := if h : y ∈ range R.embed then h.choose else 0

theorem represent_eq {y : R.Space} (hy : y ∈ range R.embed) : R.embed (R.represent y) = y := by
  rw [represent,dite_eq_left hy]
  exact hy.choose_spec

def system (D : Submodule ℝ (A × B)) (T : B → X.Space)
    (h : ∀ a z, (a,z) ∈ D → ∀ y, ⟪R.embed z,R.embed y⟫ = ⟪X.embed a,T y⟫) :
    FirstOrder X.Space R.Space where
  graph := D.map (X.embed.prodMap R.embed)
  test := range R.embed
  dense := R.dense
  adj y := T (R.represent y)
  by_parts := by
    rintro _ ⟨⟨a,z⟩,hz,rfl⟩ y hy
    change ⟪R.embed z,y⟫ = ⟪X.embed a,T (R.represent y)⟫
    exact (congrArg (fun w => ⟪R.embed z,w⟫) (R.represent_eq hy).symm).trans
      (h a z hz (R.represent y))

end EnergySpace

namespace Projective.Pole

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {n k : ℕ} [Fact (finrank ℝ W = n+1+1)]
  [NeZero n] (o : Orientation ℝ W (Fin (n+1+1))) {H Z : W → ℝ} {t p : ℝ}
  (S : Submodule ℝ (sections W n k)) (hH : Support H) (hZ : Support Z)
  (hp : p ∈ Icc (0 : ℝ) 1) (ht : 0 < t)
  (hg : ∀ u, onSphere (Z-H) u = t → GoodLevel o H Z p u)

def operator (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1) (ht : 0 < t)
    (hg : ∀ u, onSphere (Z-H) u = t → GoodLevel o H Z p u) (S : Submodule ℝ (sections W n k)) :
    FirstOrder (energyHilbert o k hH hZ ht hp) (testSpace o hH hZ hp ht S).Space :=
  let X := integralSpace o k hH hZ hp ht
  let R := testSpace o hH hZ hp ht S
  X.system R (domain o S H Z p t) (fun z => -X.embed z.val.2.1 - X.embed z.val.2.2)
    (fun _ _ hz y => operator_parts o S hH hZ hp ht hg hz y)

set_option maxHeartbeats 650000 in
theorem operator_realizes :
    let X := integralSpace o k hH hZ hp ht
    ∀ z ∈ (operator o hH hZ hp ht hg S).graph,
      ∃ (a : sections W n k) (E : sphere (0 : W) 1 → ℝ),
        X.embed a = z.1 ∧ Absolute o H Z p t a.val ∧ Residual o H Z p t a.val E ∧
        IntegrableOn E {u | t < onSphere (Z-H) u} (roundMeasure W n) ∧
        (∫ u in {u | t < onSphere (Z-H) u}, E u ∂(roundMeasure W n)) = ‖z.2‖^2 := by
  intro X
  rintro _ ⟨⟨a,z⟩,hz,rfl⟩
  exact ⟨a,testError o S z,rfl,hz.1,domain_error o S hH hZ hp ht hz,
    testError_integrable o S hH hZ hp ht z,testError_eq o S hH hZ hp ht z⟩

set_option maxHeartbeats 650000 in
theorem operator_adjoint (a : sections W n k)
    (hc : ∀ b ∈ insert a (S : Set (sections W n k)), HasD (k := k+1) o (Z-H) t b 0) :
    let X := integralSpace o k hH hZ hp ht
    let D := operator o hH hZ hp ht hg S
    ∀ y ∈ D.test, ∃ d ∈ S, ∀ b ∈ insert a (S : Set (sections W n k)),
      ⟪X.embed b,D.adj y⟫ = ⟪X.embed b,X.embed d⟫ := by
  intro X D y _
  let z := (testSpace o hH hZ hp ht S).represent y
  have hz : IsTest o H Z p t S z.val := z.prop
  refine ⟨-z.val.2.1,S.neg_mem hz.variation,fun b hb => ?_⟩
  exact operator_closed o S hH hZ hp ht hg (hc b hb) z

def graphData (a : sections W n k)
    (hc : ∀ b ∈ insert a (S : Set (sections W n k)), HasD (k := k+1) o (Z-H) t b 0)
    (J : (operator o hH hZ hp ht hg S).Smoothing) :
    GraphData o hH hZ ht hp a S (testSpace o hH hZ hp ht S).Space where
  system := operator o hH hZ hp ht hg S
  smoothing := J
  adjoint := operator_adjoint o S hH hZ hp ht hg a hc
  realize := operator_realizes o S hH hZ hp ht hg

end Projective.Pole

end

end Dar.Forms
