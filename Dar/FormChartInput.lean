module

public import Dar.FormLocalSmooth
public import Dar.FormLocalIntegral

@[expose] public section

/-!
# Restriction in the integral norm

On a compact part of a straightened chart, pulling a field back to
the model plane is bounded from the integral norm to ordinary L².
This gives a canonical local representative of an element of the
completion without a choice of global measurable form.
-/

open Module Metric Filter TauCeti Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms

noncomputable section

theorem local_norm_sq {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    {μ : Measure X} {f : X → Y} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp,← eLpNorm_norm f hf.aestronglyMeasurable,← Lp.norm_toLp _ hf.norm,
    ← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.norm.coeFn_toLp] with x hx
  rw [hx,Real.inner_apply,pow_two]

namespace Projective.Pole.Fitted

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] {o : Orientation ℝ W (Fin (n+1+1))}
  {u : sphere (0 : W) 1} {F B H Z : W → ℝ} {t p : ℝ} {e z : Plane n}
  (A : Fitted o u F B t e) {K : Set (Plane n)} (hK : IsCompact K) (hi : K ⊆ A.D.target)

omit [FiniteDimensional ℝ W] in
theorem pull_regular (hz : z ∈ A.D.target) (a : fields W n k) :
    ContDiffAt ℝ 2 (parameterPull A.param a.val) z := by
  have he : parameterPull A.param a.val =ᶠ[𝓝 z] fun y =>
      (parameterPull (ψ o u) a.val (A.D.symm y)).compContinuousLinearMap
        (fderiv ℝ A.D.symm y) := by
    filter_upwards [A.D.open_target.mem_nhds hz] with y hy
    rw [← A.pull_forward hy]
    change parameterPull A.param a.val y = (parameterPull A.param a.val y).compContinuousLinearMap
      ((A.D.forward y).comp (fderiv ℝ A.D.symm y))
    rw [A.D.forward_inverse hy]
    rfl
  have h := A.D.inverse_smooth hz
  have ha := (center_regular o a.prop u).contDiffAt.comp z (h.of_le (by simp))
  exact (((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := ℝ) (E := Plane n) (F := Plane n) (G := ℝ) (ι := Fin k) 2).contDiffAt.comp z
      (h.fderiv_right (m := 2) (by simp))).clm_apply ha).congr_of_eventuallyEq he

def localMeasure (K : Set (Plane n)) := volume.restrict (K ∩ A.active)

omit [FiniteDimensional ℝ W] in
include hK hi in
theorem pull_mem (a : fields W n k) :
    MemLp (parameterPull A.param a.val) 2 (A.localMeasure K) := by
  have hc : ContinuousOn (parameterPull A.param a.val) K :=
    fun _ hz => (A.pull_regular (hi hz) a).continuousAt.continuousWithinAt
  have hm : MeasurableSet (K ∩ A.active) := hK.measurableSet.inter A.active_open.measurableSet
  have h := (hc.mono inter_subset_left).aestronglyMeasurable (μ := volume) hm
  exact (memLp_two_iff_integrable_sq_norm h).mpr
    (((hc.norm.pow 2).integrableOn_compact hK).mono_set inter_subset_left)

def restrictField (hK : IsCompact K) (hi : K ⊆ A.D.target) (k : ℕ) :
    fields W n k →ₗ[ℝ] Lp (Form (Plane n) k) 2 (A.localMeasure K) where
  toFun a := (A.pull_mem hK hi a).toLp _
  map_add' a b := by
    apply Lp.ext
    filter_upwards [(A.pull_mem hK hi (a+b)).coeFn_toLp,
      Lp.coeFn_add ((A.pull_mem hK hi a).toLp _) ((A.pull_mem hK hi b).toLp _),
      (A.pull_mem hK hi a).coeFn_toLp,(A.pull_mem hK hi b).coeFn_toLp] with z hz h h₁ h₂
    rw [hz,h,Pi.add_apply,h₁,h₂,Submodule.coe_add,parameterPull,mpullback_add]
    rfl
  map_smul' c a := by
    apply Lp.ext
    filter_upwards [(A.pull_mem hK hi (c • a)).coeFn_toLp,
      Lp.coeFn_smul c ((A.pull_mem hK hi a).toLp _),
      (A.pull_mem hK hi a).coeFn_toLp] with z hz h h'
    rw [RingHom.id_apply,hz,h,Pi.smul_apply,h',Submodule.coe_smul_of_tower,parameterPull,mpullback_smul]
    rfl

variable [MeasurableSpace W] [BorelSpace W]
  (hF : Defining F) (hB : Support B) (hs : SmoothAway F) (hb : SmoothAway B) (ht : 0 < t)

include hF hB hs hb ht in
theorem restriction_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : fields W n k,
      ‖A.restrictField hK hi k a‖^2 ≤ C * fieldIntegral o F B t a a := by
  obtain ⟨C,hC,h⟩ := A.pair_bounds hF hB hs hb k hK hi
  refine ⟨C,hC,fun a => ?_⟩
  let b := parameterPull A.param a.val
  have ha := (A.region_integral hF hB ht a a).1
  have hm := A.pull_mem hK hi a
  have hi' : IntegrableOn (fun z => ‖b z‖^2) (K ∩ A.active) :=
    (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hn : 0 ≤ᵐ[volume.restrict A.active] A.localPair a a := by
    filter_upwards [ae_restrict_mem A.active_open.measurableSet] with z hz
    change 0 ≤ A.localPair a a z
    by_cases he : b z = 0
    · simpa only [localPair,show parameterPull A.param a.val z = 0 from he,zero_smul,
        ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul] using
        (A.pair_scale z (0 : Form (Plane n) k) 0).ge
    · exact (A.pair_pos hF hB hz.1 he).le
  have hsub : K ∩ A.active ≤ᵐ[volume] A.active := Eventually.of_forall fun _ h => h.2
  change ‖hm.toLp b‖ ^ 2 ≤ _
  rw [local_norm_sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((setIntegral_mono_set ha hn hsub).trans (A.localPair_integral_le hF hB ht a)) hC.le)
  rw [← integral_const_mul]
  exact setIntegral_mono_on hi' ((ha.mono_set inter_subset_right).const_mul C)
    (hK.measurableSet.inter A.active_open.measurableSet) fun z hz => (h z hz.1 (b z)).2

end Projective.Pole.Fitted

end

end Dar.Forms
