module

public import Dar.FormLocalMetric

@[expose] public section

/-!
# The integral of a pair of fields over a chart

This gives an exact formula when one field is supported in the
chart. For the restriction of an arbitrary field to the chart the
integral of its squared norm is at most the full energy.
-/

open Module Metric Filter TauCeti Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole.Fitted

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] {o : Orientation ℝ W (Fin (n+1+1))}
  {u : sphere (0 : W) 1} {F B : W → ℝ} {t : ℝ} {e : Plane n}
  (A : Fitted o u F B t e) (hF : Defining F) (hB : Support B) (ht : 0 < t)

def active : Set (Plane n) := A.D.target ∩ {z | 0 < ⟪e,z⟫}

omit [FiniteDimensional ℝ W] in
theorem active_open : IsOpen A.active :=
  A.D.open_target.inter (isOpen_lt continuous_const (continuous_const.inner continuous_id))

theorem active_image :
    A.param '' A.active = A.region ∩ {v | t < onSphere F v} := by
  ext v
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨A.param_mem hz.1,(A.side_param hz.1).mpr hz.2⟩
  · rintro ⟨hv,hv'⟩
    have hr := A.read_mem hv
    exact ⟨_,⟨hr,(A.side_param hr).mp (by rwa [A.param_read hv])⟩,A.param_read hv⟩

def localPair (a b : fields W n k) (z : Plane n) : ℝ :=
  A.pair z (parameterPull A.param a.val z) (parameterPull A.param b.val z)

variable [MeasurableSpace W] [BorelSpace W]

include hF hB ht in
theorem region_integral (a b : fields W n k) :
    IntegrableOn (A.localPair a b) A.active ∧
      (∫ v in A.region ∩ {v | t < onSphere F v}, fieldPair o F B a.val b.val v
        ∂roundMeasure W n) = ∫ z in A.active, A.localPair a b z := by
  have hm := A.active_open.measurableSet
  obtain ⟨h,hi⟩ := A.param_change hF hB hm inter_subset_left (fieldPair o F B a.val b.val)
  rw [A.active_image] at h hi
  have he : EqOn (fun z => A.jac z * fieldPair o F B a.val b.val (A.param z))
      (A.localPair a b) A.active := fun _ hz => A.pair_eq hF hB hz.1 _ _
  have hi' := hi.mp ((fieldPair_integrable o hF hB ht a.prop b.prop).mono_set inter_subset_right)
  exact ⟨hi'.congr_fun he hm,h.trans (setIntegral_congr_fun hm he)⟩

include hF hB ht in
theorem localPair_integral_le (a : fields W n k) :
    (∫ z in A.active, A.localPair a a z) ≤ fieldIntegral o F B t a a := by
  rw [← (A.region_integral hF hB ht a a).2,fieldIntegral]
  refine setIntegral_mono_set (fieldPair_integrable o hF hB ht a.prop a.prop) ?_ ?_
  swap
  · exact Eventually.of_forall fun _ h => h.2
  have hm := measurableSet_lt (measurable_const (a := t))
    (hF.onSphere_smooth (n := n)).continuous.measurable
  filter_upwards [ae_restrict_mem hm] with v hv
  exact center_nonneg o hF hB (ht.trans hv) (center o a.val v)

include hF hB ht in
theorem localPair_integral_eq (a b : fields W n k)
    (ha : ∀ v ∉ A.region, a.val v = 0) :
    fieldIntegral o F B t a b = ∫ z in A.active, A.localPair a b z := by
  rw [← (A.region_integral hF hB ht a b).2,fieldIntegral]
  have hm := measurableSet_lt (measurable_const (a := t))
    (hF.onSphere_smooth (n := n)).continuous.measurable
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hm inter_subset_right
  intro v hv
  have h₀ : a.val (ψ o v 0) = 0 := by
    rw [ψ_zero]
    exact ha v (fun h => hv.2 ⟨h,hv.1⟩)
  have he : center o a.val v = 0 := by
    ext w
    unfold center parameterPull
    erw [mpullback_apply,h₀]
    rfl
  unfold fieldPair
  rw [he]
  have h₁ : centerPair o F B v (0 : Form (Plane n) k) (center o b.val v) =
      0 * centerPair o F B v 0 (center o b.val v) := by
    simpa only [zero_smul] using
      centerPair_smul o (F := F) (B := B) (u := v) 0 (0 : Form (Plane n) k) (center o b.val v)
  exact h₁.trans (zero_mul _)

end

end Dar.Forms.Projective.Pole.Fitted
