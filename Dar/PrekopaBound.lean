module

public import Dar.PrekopaScalar

@[expose] public section

/-!
# Integrability on the fibers

A tangent affine function majorizes the logarithm of the scalar
factor. Boundedness of the domain therefore gives a uniform bound
even when no boundary values have been prescribed.
-/

open Set MeasureTheory Filter Topology

namespace Dar.Prekopa

theorem log_bounded {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {O : Set X} {Q : X → ℝ} (ho : IsOpen O) (hk : IsCompact (closure O))
    (hc : ContDiffOn ℝ 2 Q O) (hp : ∀ x ∈ O, 0 < Q x) (hl : ConcaveOn ℝ O (Real.log ∘ Q)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ O, Q x ≤ c := by
  rcases O.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · exact ⟨1,one_pos,by simp⟩
  let q := Real.log ∘ Q
  let F := fderiv ℝ q x
  have hd : ContDiffAt ℝ 2 q x := (hc.log (fun z hz => (hp z hz).ne')).contDiffAt (ho.mem_nhds hx)
  have hcont : Continuous (fun z => q x + F (z-x)) :=
    continuous_const.add (F.continuous.comp (continuous_id.sub continuous_const))
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨Real.exp B, Real.exp_pos _, fun y hy => ?_⟩
  have h0 : HasDerivAt (fun t : ℝ => q (x+t • (y-x))) (F (y-x)) 0 := by
    simpa [F] using scalar_line (q:=q) x (y-x) 0 (by simpa using hd)
  have htan : q y - q x ≤ F (y-x) := by
    apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp h0).2
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ)<1 from zero_lt_one))]
      with t ht ht'
    have ht0 : 0<t := ht
    have ht1 : t<1 := ht'
    have hh := hl.2 hx hy (sub_nonneg.mpr ht1.le) ht0.le (by ring)
    rw [smul_eq_mul,smul_eq_mul,show (1-t) • x+t • y=x+t • (y-x) by
      rw [sub_smul,one_smul,smul_sub]; abel] at hh
    change (1-t) * q x + t * q y ≤ q (x+t • (y-x)) at hh
    rw [slope_def_field,sub_zero,zero_smul,add_zero,le_div_iff₀ ht0]
    linarith
  have hle := (le_abs_self _).trans (show |q x+F (y-x)|≤ B from hB y (subset_closure hy))
  rw [← Real.log_le_iff_le_exp (hp y hy)]
  change q y ≤ B
  linarith

theorem log_fiber_integrable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {O : Set (X × Y)} {Q : X × Y → ℝ} (ho : IsOpen O) (hk : IsCompact (closure O))
    (hc : ContDiffOn ℝ 2 Q O) (hp : ∀ x ∈ O, 0 < Q x) (hl : ConcaveOn ℝ O (Real.log ∘ Q))
    {g : X × Y → Z} (hg : Continuous g) (x : X) :
    IntegrableOn (fun t => Q (x,t) • g (x,t)) (fiber O x) := by
  obtain ⟨c,hc0,hc'⟩ := log_bounded ho hk hc hp hl
  obtain ⟨b,hb⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
  have hfx : Continuous (fun t : Y => (x,t)) := continuous_const.prodMk continuous_id
  have hm : MeasurableSet (fiber O x) := (ho.preimage hfx).measurableSet
  have hsub : fiber O x ⊆ Prod.snd '' closure O :=
    fun t ht => ⟨(x,t),subset_closure ht,rfl⟩
  have : IsFiniteMeasure (volume.restrict (fiber O x)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono hsub) (hk.image continuous_snd).measure_lt_top
  have hw : ContinuousOn (fun t => Q (x,t) • g (x,t)) (fiber O x) :=
    (hc.continuousOn.comp hfx.continuousOn (fun _ ht => ht)).smul (hg.comp hfx).continuousOn
  apply Integrable.of_bound (hw.aestronglyMeasurable hm) (c*b)
  filter_upwards [ae_restrict_mem hm] with y hy
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hp _ hy)]
  exact mul_le_mul (hc' _ hy) (hb _ (subset_closure hy)) (norm_nonneg _) hc0.le

end Dar.Prekopa
