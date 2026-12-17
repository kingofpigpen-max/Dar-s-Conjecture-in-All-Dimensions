module

public import Dar.FormPiece
public import Dar.FormLocalLimit

@[expose] public section

/-!
# Weighted chart inputs

The input weight has support where the output cutoff is one.
Both this identity and localization pass to completed inputs.
-/

open Module Metric Filter TauCeti Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole.ChartCover

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {n k : ℕ} [Fact (finrank ℝ W = n+1+1)]
  {o : Orientation ℝ W (Fin (n+1+1))} {H Z : W → ℝ} {t p : ℝ} {e : Plane n}
  (U : ChartCover o (Z-H) (H + p • (Z-H)) t e)
  (hH : Support H) (hZ : Support Z) (hs : SmoothAway H) (hz : SmoothAway Z)
  (ht : 0 < t) (hp : p ∈ Icc (0 : ℝ) 1)

local notation "X" => integralSpace o k hH hZ hp ht

structure Extensions (k : ℕ) where
  Q : U.family → (integralSpace o k hH hZ hp ht).Space →L[ℝ] (integralSpace o k hH hZ hp ht).Space
  R : ∀ i : U.family, (integralSpace o k hH hZ hp ht).Space →L[ℝ] i.val.Input (k+1)
  weight : ∀ i (a : sections W n k),
    Q i ((integralSpace o k hH hZ hp ht).embed a) =
      (integralSpace o k hH hZ hp ht).embed (U.weight i (k+1) a)
  total : ∀ y, ∑ i, Q i y = y
  read : ∀ i (a : sections W n k),
    R i ((integralSpace o k hH hZ hp ht).embed a) = i.val.readField (k+1) a

include hs hz in
theorem extensions_exists (k : ℕ) : Nonempty (U.Extensions hH hZ ht hp k) := by
  obtain ⟨Q,hQ,h⟩ := U.partition_operator ht hH hZ hp k
  choose R hR using fun i : U.family => i.val.A.chart_restriction i.val.C.compact
    i.val.C.inside hH hZ hs hz ht hp k
  exact ⟨⟨Q,R,hQ,h,hR⟩⟩

omit [MeasurableSpace W] [BorelSpace W] in
theorem mult_weight (i : U.family) (a : fields W n k) :
    let b := i.val.readField k (U.weight i k a)
    i.val.C.multL _ _ b = b := by
  intro b
  apply Lp.ext
  refine (i.val.C.multL_eq b).trans ?_
  filter_upwards [ae_restrict_mem i.val.measurable_patch,
    i.val.readField_eq (U.weight i k a)] with z hz' h
  have he := U.cutoff_weight i (i.val.A.param z)
  rw [i.val.A.read_param hz'.2.1] at he
  unfold b
  rw [h,U.pull_weight,smul_smul,he]

namespace Extensions

variable {U hH hZ ht hp} (D : U.Extensions hH hZ ht hp k)

theorem read_weight (i : U.family) (a : sections W n k) :
    D.R i (D.Q i ((X).embed a)) = i.val.readField (k+1) (U.weight i (k+1) a) :=
  (congrArg (D.R i) (D.weight i a)).trans (D.read i (U.weight i (k+1) a))

include D in
theorem weighted (i : U.family) (x : (X).Space) :
    i.val.C.multL _ _ (D.R i (D.Q i x)) = D.R i (D.Q i x) := by
  have hc := (D.R i).continuous.comp (D.Q i).continuous
  refine (X).dense.induction_on x (isClosed_eq ((i.val.C.multL _ _).continuous.comp hc) hc)
    fun a => ?_
  rw [D.read_weight]
  exact U.mult_weight i a

include D in
theorem supported (i : U.family) (x : (X).Space) :
    D.Q i x ∈ closure ((X).embed '' (i.val.A.localized (tsupport i.val.C.θ)
      (k+1) : Set (fields W n (k+1)))) := by
  refine (X).dense.induction_on x (isClosed_closure.preimage (D.Q i).continuous) fun a => ?_
  rw [D.weight]
  exact subset_closure ⟨_,U.localized_weight i a,rfl⟩

end Extensions

end

end Dar.Forms.Projective.Pole.ChartCover
