module

public import Dar.FormChartInput

@[expose] public section

/-!
# The reverse local estimate for supported fields

On fields supported in a compact subchart, the ordinary L² norm
of the pullback controls the global energy norm. The localization
condition is linear and is satisfied by every inserted component.
-/

open Module Metric Filter TauCeti Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] {o : Orientation ℝ W (Fin (n+1+1))}
  {u : sphere (0 : W) 1} {F B H Z : W → ℝ} {t p : ℝ} {e : Plane n}

namespace Fitted

variable (A : Fitted o u F B t e) {K : Set (Plane n)}

def localized (K : Set (Plane n)) (k : ℕ) : Submodule ℝ (fields W n k) where
  carrier := {a | (∀ v ∉ A.region, a.val v = 0) ∧
    ∀ z ∈ A.active, z ∉ K → parameterPull A.param a.val z = 0}
  zero_mem' := by
    refine ⟨fun _ _ => rfl,fun z _ _ => ?_⟩
    rw [Submodule.coe_zero,parameterPull,mpullback_zero]
    rfl
  add_mem' := by
    intro a b ha hb
    refine ⟨fun v hv => ?_,fun z hz h => ?_⟩
    · rw [Submodule.coe_add,Pi.add_apply,ha.1 v hv,hb.1 v hv,zero_add]
    · change parameterPull A.param (a+b : fields W n k).val z = 0
      rw [Submodule.coe_add,parameterPull,mpullback_add]
      change parameterPull A.param a.val z + parameterPull A.param b.val z = 0
      rw [ha.2 _ hz h,hb.2 _ hz h,zero_add]
  smul_mem' := by
    intro c a ha
    refine ⟨fun v hv => ?_,fun z hz h => ?_⟩
    · rw [Submodule.coe_smul_of_tower,Pi.smul_apply,ha.1 v hv,smul_zero]
    · change parameterPull A.param (c • a : fields W n k).val z = 0
      rw [Submodule.coe_smul_of_tower,parameterPull,mpullback_smul]
      change c • parameterPull A.param a.val z = 0
      rw [ha.2 _ hz h,smul_zero]

variable [MeasurableSpace W] [BorelSpace W]
  (hK : IsCompact K) (hi : K ⊆ A.D.target)
  (hF : Defining F) (hB : Support B) (hs : SmoothAway F) (hb : SmoothAway B) (ht : 0 < t)

include hF hB hs hb ht in
theorem reverse_bound (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ a ∈ A.localized K k,
    fieldIntegral o F B t a a ≤ C * ‖A.restrictField hK hi k a‖^2 := by
  obtain ⟨C,hC,h⟩ := A.pair_bounds hF hB hs hb k hK hi
  refine ⟨C,hC,fun a ha => ?_⟩
  have he : (∫ z in A.active, A.localPair a a z) = ∫ z in K ∩ A.active, A.localPair a a z := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero A.active_open.measurableSet
      inter_subset_right
    intro z hz
    have hz' := ha.2 z hz.1 (fun h => hz.2 ⟨h,hz.1⟩)
    rw [localPair,hz']
    simpa only [smul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul] using
      A.pair_scale z (0 : Form (Plane n) k) 0
  rw [A.localPair_integral_eq hF hB ht a a ha.1,he]
  have hm := A.pull_mem hK hi a
  change _ ≤ C * ‖hm.toLp _‖^2
  rw [local_norm_sq,← integral_const_mul]
  exact setIntegral_mono_on
    ((A.region_integral hF hB ht a a).1.mono_set inter_subset_right)
    (((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm).const_mul C)
    (hK.measurableSet.inter A.active_open.measurableSet)
    fun z hz => (h z hz.1 (parameterPull A.param a.val z)).1

end Fitted

theorem LocalChart.localized_insert (L : LocalChart o F B t e)
    {α : Plane n → Form (Plane n) k} (hα : ContDiff ℝ ∞ α) :
    asField (L.insert hα) ∈ L.A.localized (tsupport L.C.θ) k := by
  refine ⟨fun v hv => L.outside_insert hα hv,fun z hz h => ?_⟩
  change parameterPull L.A.param (L.insert hα).val z = 0
  rw [L.pull_insert hα hz.1,image_eq_zero_of_notMem_tsupport h,zero_smul]

end

end Dar.Forms.Projective.Pole
