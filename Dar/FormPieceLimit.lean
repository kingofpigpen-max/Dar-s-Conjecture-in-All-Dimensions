module

public import Dar.FormPieceWeight

@[expose] public section

/-!
# Limits of the weighted regularizations

For each chart, the smoothed piece varies continuously with the
input and tends to the weighted input in the global energy norm.
Both assertions follow from their local counterparts.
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

def smoothPiece (i : U.family) (x : (X).Space) : sections W n k :=
  i.val.piece φ hr (D.R i (D.Q i x))

theorem smoothPiece_embed (i : U.family) (a : sections W n k) :
    D.smoothPiece φ hr i ((X).embed a) =
      i.val.piece φ hr (i.val.readField (k+1) (U.weight i (k+1) a)) := by
  rw [smoothPiece,D.read_weight]

theorem smoothPiece_read (i : U.family) (x : (X).Space) :
    D.R i ((X).embed (D.smoothPiece φ hr i x)) =
      i.val.readPiece φ hr (k+1) (D.R i (D.Q i x)) := by
  rw [D.read]
  exact i.val.read_piece φ hr _

set_option maxHeartbeats 750000 in
include hs hz in
theorem smoothPiece_continuous (i : U.family) :
    Continuous fun x => (X).embed (D.smoothPiece φ hr i x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine i.val.A.transfer_limit i.val.C.compact i.val.C.inside hH hZ hs hz ht hp
    (f := D.smoothPiece φ hr i) (fun _ => i.val.localized_piece φ hr _) (D.R i)
    (D.read i) _ (subset_closure ⟨_,i.val.localized_piece φ hr _,rfl⟩) ?_
  have hc : Continuous fun y => D.R i ((X).embed (D.smoothPiece φ hr i y)) := by
    simp only [D.smoothPiece_read]
    exact (i.val.readPiece φ hr (k+1)).continuous.comp
      ((D.R i).continuous.comp (D.Q i).continuous)
  exact hc.tendsto x

set_option maxHeartbeats 750000 in
include hs hz in
theorem smoothPiece_limit {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hl : Tendsto r atTop atTop)
    (i : U.family) (x : (X).Space) :
    Tendsto (fun j => (X).embed (D.smoothPiece φ (hr j) i x)) atTop (𝓝 (D.Q i x)) := by
  refine i.val.A.transfer_limit i.val.C.compact i.val.C.inside hH hZ hs hz ht hp
    (f := fun j => D.smoothPiece φ (hr j) i x) (fun j => i.val.localized_piece φ (hr j) _)
    (D.R i) (D.read i) _ (D.supported i x) ?_
  exact (i.val.read_piece_limit φ hr hl _ (D.weighted i x)).congr'
    (Eventually.of_forall fun j => (D.smoothPiece_read φ (hr j) i x).symm)

end

end Dar.Forms.Projective.Pole.ChartCover.Extensions
