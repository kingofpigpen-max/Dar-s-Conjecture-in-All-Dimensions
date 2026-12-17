module

public import Dar.FormWeights

@[expose] public section

/-!
# The partition identity in the completion

The integrated identity first holds against an arbitrary test
field, hence in the completed space by density. The resulting
operator identity extends to every input by continuity.
-/

open Module Metric Filter TauCeti Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole.ChartCover

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {n k : ℕ} [Fact (finrank ℝ W = n+1+1)]
  {o : Orientation ℝ W (Fin (n+1+1))} {F B H Z : W → ℝ} {t p : ℝ} {e : Plane n}
  (D : ChartCover o F B t e) (hF : Defining F) (hB : Support B) (ht : 0 < t)

include hF hB ht in
theorem weight_integral (a b : fields W n k) :
    ∑ i : D.family, fieldIntegral o F B t (D.weight i k a) b = fieldIntegral o F B t a b := by
  unfold fieldIntegral
  rw [← integral_finsetSum _ (fun i _ =>
    fieldPair_integrable o hF hB ht (D.weight i k a).prop b.prop)]
  apply setIntegral_congr_fun (measurableSet_lt measurable_const
    (hF.onSphere_smooth (n := n)).continuous.measurable)
  intro v hv
  change ∑ i : D.family, fieldPair o F B (D.weight i k a).val b.val v =
    fieldPair o F B a.val b.val v
  have hc (i : D.family) : center o (D.weight i k a).val v = D.w i v • center o a.val v := by
    simpa only [center,ψ_zero] using D.pull_weight i a (ψ o v) 0
  simp only [fieldPair,hc,centerPair_smul,← Finset.sum_mul]
  rw [D.w.sum_finsupport' v (le_of_lt hv) (Finset.subset_univ _),one_mul]

variable (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1)
  (U : ChartCover o (Z-H) (H + p • (Z-H)) t e)

theorem partition_embed (a : sections W n k) :
    let X := integralSpace o k hH hZ hp ht
    ∑ i : U.family, X.embed (U.weight i (k+1) a) = X.embed a := by
  intro X
  apply ext_inner_right ℝ
  intro y
  refine X.dense.induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) fun b => ?_
  rw [sum_inner]
  refine Eq.trans (Finset.sum_congr rfl (fun i _ =>
    fieldIntegral_inner o ht hH hZ hp (k := k) (U.weight i (k+1) a) b)) ?_
  exact (U.weight_integral (hH.difference hZ) (hH.segment hZ hp) ht (k := k+1) a b).trans
    (fieldIntegral_inner o ht hH hZ hp a b).symm

theorem partition_operator (k : ℕ) :
    let X := integralSpace o k hH hZ hp ht
    ∃ R : U.family → X.Space →L[ℝ] X.Space,
      (∀ i (a : sections W n k), R i (X.embed a) = X.embed (U.weight i (k+1) a)) ∧
      ∀ y, ∑ i, R i y = y := by
  intro X
  choose R hR using fun i => U.weight_operator ht hH hZ hp k i
  refine ⟨R,hR,fun y => X.dense.induction_on y
    (isClosed_eq (by fun_prop) continuous_id) ?_⟩
  intro a
  exact (Finset.sum_congr rfl (fun i _ => hR i a)).trans (U.partition_embed ht hH hZ hp a)

end

end Dar.Forms.Projective.Pole.ChartCover
