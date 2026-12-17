module

public import Dar.FormLpCutoff
public import Dar.FormWeightSum

@[expose] public section

/-!
# Regularization in one spherical chart

The chart input lives in a local L² space. The output has a
smooth representative in the graph. Its restriction to the
chart agrees with the corresponding bounded linear operator.
-/

open Module Metric Filter TauCeti Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole.LocalChart

open Halfspace Vanishing

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] {o : Orientation ℝ W (Fin (n+1+1))}
  {F B H Z : W → ℝ} {t p : ℝ} {e : Plane n}
  (L : LocalChart o F B t e) (φ : ContDiffBump (0 : Plane n)) {r : ℝ} (hr : 0 < r)

abbrev patch := tsupport L.C.θ ∩ L.A.active

theorem measurable_patch : MeasurableSet L.patch :=
  (isClosed_tsupport _).measurableSet.inter L.A.active_open.measurableSet

abbrev Input (k : ℕ) := Lp (Form (Plane n) k) 2 (volume.restrict L.patch)

abbrev readField (k : ℕ) : fields W n k →ₗ[ℝ] L.Input k :=
  L.A.restrictField L.C.compact L.C.inside k

theorem readField_eq (a : fields W n k) :
    L.readField k a =ᵐ[volume.restrict L.patch] parameterPull L.A.param a.val :=
  (L.A.pull_mem L.C.compact L.C.inside a).coeFn_toLp

def piece (a : L.Input k) : fields W n k :=
  asField (L.insert (regular_smooth e L.measurable_patch φ hr a))

theorem localized_piece (a : L.Input k) :
    L.piece φ hr a ∈ L.A.localized (tsupport L.C.θ) k :=
  L.localized_insert (regular_smooth e L.measurable_patch φ hr a)

def readPiece (k : ℕ) : L.Input k →L[ℝ] L.Input k :=
  (L.C.multL _ _).comp ((restrictL L.patch).comp (regularL e L.measurable_patch φ hr k))

theorem read_piece (a : L.Input k) :
    L.readField k (L.piece φ hr a) = L.readPiece φ hr k a := by
  let b := regularL e L.measurable_patch φ hr k a
  apply Lp.ext
  refine (L.readField_eq _).trans (EventuallyEq.trans ?_
    (L.C.multL_eq (restrictL L.patch b)).symm)
  filter_upwards [ae_restrict_mem L.measurable_patch,restrictLp_eq L.patch b,
    ae_restrict_of_ae (regularL_eq e L.measurable_patch φ hr a)] with z hz hb he
  change parameterPull L.A.param (L.insert (regular_smooth e L.measurable_patch φ hr a)).val z = L.C.θ z • restrictLp L.patch b z
  rw [L.pull_insert _ hz.2.1,hb]
  exact congrArg (L.C.θ z • ·) he.symm

theorem read_piece_limit {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop atTop)
    (a : L.Input k) (ha : L.C.multL _ _ a = a) :
    Tendsto (fun j => L.readPiece φ (hr j) k a) atTop (𝓝 a) := by
  have h := regularL_restrict_limit e L.measurable_patch φ (fun _ hz => hz.2.2) hr ht a
  have hl := ((L.C.multL _ _).continuous.tendsto _).comp h
  rw [ha] at hl
  exact hl

variable {A : Opens (RadialSphere W)}
  (hH : Support H) (hZ : Support Z) (hs : SmoothAway H) (hz : SmoothAway Z)
  (ht : 0 < t) (hA : ∀ u, 0 < onSphere (Z-H) u → u ∈ A)
  (hp : p ∈ Icc (0 : ℝ) 1)
  (D : LocalChart o (Z-H) (H + p • (Z-H)) t e)

set_option maxHeartbeats 800000 in
include hs hz hp in
theorem piece_domain (a : D.Input (k+1)) :
    let S := exactCutoffs (n := n) k hH hZ ht hA
    ∃ z : tests o H Z p t S, (D.piece φ hr a,z) ∈ domain o S H Z p t := by
  have h := D.absolute_insert hH hZ hp ht (regular_smooth e D.measurable_patch φ hr a)
    (regular_invariant e D.measurable_patch φ hr a)
  exact smooth_domain o hH hZ hs hz ht hA hp _ h.1 h.2

end

end Dar.Forms.Projective.Pole.LocalChart
