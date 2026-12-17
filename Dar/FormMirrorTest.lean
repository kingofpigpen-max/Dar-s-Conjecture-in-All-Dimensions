module

public import Dar.FormMirrorApply
public import Dar.FormNormalSmooth

@[expose] public section

/-!
# The comparison test in a fitted chart

The dual operator reverses the order of the two weights. Its
upper component has vanishing normal part by reflection.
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

def inputWeight : Plane n → ℝ := (U.w i) ∘ i.val.A.param

omit [MeasurableSpace W] [BorelSpace W] in
theorem smooth_inputWeight (z) (hm : z ∈ i.val.A.D.target) :
    ContDiffAt ℝ ∞ (U.inputWeight i) z :=
  contMDiffAt_iff_contDiffAt.mp (((U.w i).contMDiff _).comp z (i.val.A.smooth_param hm))

omit [MeasurableSpace W] [BorelSpace W] in
theorem scaled_input (a : fields W n k) :
    i.val.Scaled (U.inputWeight i) (i.val.readField k a)
      (i.val.readField k (U.weight i k a)) := by
  filter_upwards [i.val.readField_eq a,i.val.readField_eq (U.weight i k a)] with z hz hw
  rw [hz,hw,U.pull_weight]
  rfl

def dualInput (a : fields W n k) : i.val.Input k :=
  i.val.C.multL _ _ (i.val.readField _ a)

omit [MeasurableSpace W] [BorelSpace W] in
theorem scaled_dual (a : fields W n k) :
    i.val.Scaled i.val.C.θ (i.val.readField k a) (U.dualInput i a) :=
  i.val.C.multL_eq _

def dualPiece (a : fields W n k) : SmoothForm (𝓡 (n+1)) (RadialSphere W) ℝ k :=
  let c := i.val.insert (regular_smooth e i.val.measurable_patch φ hr (U.dualInput i a))
  ⟨fun v => U.w i v • c.val v,
    (IsSmoothForm.fun_smul c.isSmoothForm (U.w i).contMDiff).mem_smoothBundleForms⟩

omit [MeasurableSpace W] [BorelSpace W] in
theorem prepared_dual (a : fields W n k) :
    i.val.Prepared (U.inputWeight i) φ hr (U.dualInput i a)
      (asField (U.dualPiece φ i hr a)) := by
  let c := U.dualInput i a
  change i.val.Prepared _ _ _ _ (U.weight i k (i.val.piece φ hr c))
  refine ⟨i.val.confined_of_localized (U.localized_weight i _),fun z hm => ?_⟩
  have he := U.cutoff_weight i (i.val.A.param z)
  rw [i.val.A.read_param hm] at he
  rw [U.pull_weight,(i.val.prepared_piece φ hr c).2 _ hm,smul_smul,mul_comm,he]
  rfl

omit [MeasurableSpace W] [BorelSpace W] in
include hH hZ hp ht in
theorem absolute_dual (a : fields W n (k+1)) :
    Absolute o H Z p t (U.dualPiece φ i hr a).val := by
  let c := U.dualInput i a
  let b := i.val.piece φ hr c
  have ha : Absolute o H Z p t b.val :=
    (i.val.absolute_insert hH hZ hp ht (regular_smooth e i.val.measurable_patch φ hr c)
      (regular_invariant e i.val.measurable_patch φ hr c)).1
  change Absolute o H Z p t (U.weight i _ b).val
  intro v x hx
  rw [U.pull_weight,ContinuousAlternatingMap.curryLeft_smul,_root_.smul_apply,ha v x hx,smul_zero]

omit [MeasurableSpace W] [BorelSpace W] in
include hH hZ hs hz hp ht in
theorem dual_test (y : tests o H Z p t S) :
    ∃ z : tests o H Z p t S,
      i.val.Prepared (U.inputWeight i) φ hr (U.dualInput i y.val.1.1) z.val.1.1 ∧
      i.val.Prepared (U.inputWeight i) φ hr (U.dualInput i y.val.1.2) z.val.1.2 := by
  obtain ⟨z,he⟩ := smooth_test o hH hZ hs hz ht hA hp (U.dualPiece φ i hr y.val.1.1)
    (U.dualPiece φ i hr y.val.1.2) (U.absolute_dual hH hZ ht hp φ i hr _)
  refine ⟨z,?_⟩
  rw [he]
  exact ⟨U.prepared_dual φ i hr _,U.prepared_dual φ i hr _⟩

end ChartCover

end

end Dar.Forms.Projective.Pole
