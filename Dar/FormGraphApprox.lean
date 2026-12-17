module

public import Dar.FormPieceLimit

@[expose] public section

/-!
# A spherical approximate identity in the graph

The operator is defined on the entire Hilbert completion. Its
values are represented by fields satisfying both absolute
boundary conditions, and the graph witnesses are actual tests.
-/

open Module Metric Filter TauCeti Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole.ChartCover.Extensions

open Vanishing

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {n k : ℕ} [Fact (finrank ℝ W = n+1+1)]
  {o : Orientation ℝ W (Fin (n+1+1))} {H Z : W → ℝ} {t p : ℝ} {e : Plane n}
  {U : ChartCover o (Z-H) (H + p • (Z-H)) t e}
  {hH : Support H} {hZ : Support Z} (hs : SmoothAway H) (hz : SmoothAway Z)
  {ht : 0 < t} {hp : p ∈ Icc (0 : ℝ) 1} (D : U.Extensions hH hZ ht hp k)
  (φ : ContDiffBump (0 : Plane n)) {r : ℝ} (hr : 0 < r)

local notation "X" => integralSpace o k hH hZ hp ht

def regularize (x : (X).Space) : sections W n k :=
  ∑ i : U.family, D.smoothPiece φ hr i x

theorem regularize_embed (a : sections W n k) :
    D.regularize φ hr ((X).embed a) = ∑ i : U.family,
      (i.val.piece φ hr (i.val.readField (k+1) (U.weight i (k+1) a)) : sections W n k) :=
  Finset.sum_congr rfl fun i _ => D.smoothPiece_embed φ hr i a

include hs hz in
theorem regularize_continuous :
    Continuous fun x => (X).embed (D.regularize φ hr x) := by
  simp only [regularize,map_sum]
  exact continuous_finsetSum _ fun i _ => D.smoothPiece_continuous hs hz φ hr i

include hs hz in
theorem regularize_limit {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hl : Tendsto r atTop atTop)
    (x : (X).Space) :
    Tendsto (fun j => (X).embed (D.regularize φ (hr j) x)) atTop (𝓝 x) := by
  simp only [regularize,map_sum]
  simpa only [D.total] using! tendsto_finsetSum Finset.univ
    (fun i _ => D.smoothPiece_limit hs hz φ hr hl i x)

theorem sum_domain {A B : Type*} [AddCommMonoid A] [Module ℝ A] [AddCommMonoid B] [Module ℝ B]
    (S : Submodule ℝ (A × B)) {ι : Type*} [Fintype ι] (f : ι → A)
    (h : ∀ i, ∃ z : B, (f i,z) ∈ S) :
    ∃ z : B, (∑ i, f i,z) ∈ S := by
  choose z hz' using h
  refine ⟨∑ i, z i,?_⟩
  rw [prod_mk_sum]
  exact Submodule.sum_mem _ (fun i _ => hz' i)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1500000 in
include hs hz in
theorem regularize_domain {A : Opens (RadialSphere W)}
    (hA : ∀ u, 0 < onSphere (Z-H) u → u ∈ A) (x : (X).Space) :
    let S := exactCutoffs (n := n) k hH hZ ht hA
    ∃ z : tests o H Z p t S, (D.regularize φ hr x,z) ∈ domain o S H Z p t := by
  intro S
  refine sum_domain (A := fields W n (k+1)) (B := tests o H Z p t S) (domain o S H Z p t)
    (fun i : U.family => i.val.piece φ hr (D.R i (D.Q i x))) (fun i => ?_)
  exact i.val.piece_domain φ hr hH hZ hs hz ht hA hp (D.R i (D.Q i x))

end

end Dar.Forms.Projective.Pole.ChartCover.Extensions
