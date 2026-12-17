module

public import Dar.CurvatureShift
public import Dar.CurvatureLower
public import Dar.NormalTest
public import Mathlib.Topology.MetricSpace.ThickenedIndicator
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# From continuous curvature tests to pointwise density inequalities

Continuous nonnegative tests compare the integrals on closed normal
sets by bounded convergence. Inner regularity and a countable dense set
of exterior vectors then give a simultaneous operator inequality.
-/

open TopologicalSpace Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal
namespace Dar.Boundary
open Competitor

private theorem ae_nonpos_of_closed {U : Type*} [MetricSpace U] [CompactSpace U]
    [MeasurableSpace U] [BorelSpace U] {η : Measure U} [IsFiniteMeasure η]
    {f : U → ℝ} (hf : Integrable f η)
    (h : ∀ S : Set U, IsClosed S → (∫ u in S, f u ∂η) ≤ 0) :
    ∀ᵐ u ∂η, f u ≤ 0 := by
  let g := hf.aestronglyMeasurable.mk f
  have hg : Measurable g := hf.aestronglyMeasurable.measurable_mk
  have he : f =ᵐ[η] g := hf.aestronglyMeasurable.ae_eq_mk
  have h' : ∀ᵐ u ∂η, g u ≤ 0 := by
    rw [ae_iff]
    by_contra hn
    have hpos : 0 < η {u | 0 < g u} := by
      apply pos_iff_ne_zero.mpr
      simpa only [not_le] using hn
    have hm : MeasurableSet {u | 0 < g u} := measurableSet_lt measurable_const hg
    obtain ⟨S,hS,hc,hp⟩ := hm.exists_lt_isCompact_of_ne_top (measure_ne_top η _) hpos
    have ha : 0 ≤ᵐ[η.restrict S] g :=
      (ae_restrict_mem hc.measurableSet).mono fun _ hx => (show 0 < g _ from hS hx).le
    have hb : 0 < η (Function.support g ∩ S) := by
      refine hp.trans_le (measure_mono ?_)
      exact fun u hu => ⟨(show 0 < g u from hS hu).ne',hu⟩
    have hi := (setIntegral_pos_iff_support_of_nonneg_ae ha (hf.congr he).integrableOn).mpr hb
    exact hi.not_ge ((integral_congr_ae (ae_restrict_of_ae he.symm)).trans_le (h S hc.isClosed))
  filter_upwards [he,h'] with u hu hu'
  exact hu.trans_le hu'

theorem ae_le_of_continuous_test {U : Type*} [MetricSpace U] [CompactSpace U]
    [MeasurableSpace U] [BorelSpace U] {η : Measure U} [IsFiniteMeasure η]
    {f g : U → ℝ} (hf : Integrable f η) (hg : Integrable g η)
    (h : ∀ a : U → ℝ, Continuous a → (∀ u, 0 ≤ a u) →
      (∫ u, f u * a u ∂η) ≤ ∫ u, g u * a u ∂η) :
    ∀ᵐ u ∂η, f u ≤ g u := by
  suffices hh : ∀ᵐ u ∂η, (f-g) u ≤ 0 from hh.mono fun _ hu => sub_nonpos.mp hu
  apply ae_nonpos_of_closed (hf.sub hg)
  intro S hS
  obtain ⟨r,_,hr,hz⟩ : ∃ r, StrictAnti r ∧ (∀ i : ℕ, r i ∈ Ioo 0 1) ∧
      Tendsto r atTop (𝓝 (0 : ℝ)) := exists_seq_strictAnti_tendsto' zero_lt_one
  let a := fun (i : ℕ) (u : U) => (thickenedIndicator (hr i).1 S u : ℝ)
  have ha (i) : Continuous (a i) :=
    NNReal.continuous_coe.comp (thickenedIndicator (hr i).1 S).continuous
  have ha' (i) (u) : 0 ≤ a i u := NNReal.coe_nonneg _
  have hl (i) (u) : ‖a i u‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (ha' _ _)]
    exact_mod_cast thickenedIndicator_le_one (hr i).1 S u
  have ht (F : U → ℝ) (hF : Integrable F η) :
      Tendsto (fun i => ∫ u, F u * a i u ∂η) atTop (𝓝 (∫ u in S, F u ∂η)) := by
    rw [←integral_indicator hS.measurableSet]
    refine tendsto_integral_of_dominated_convergence (fun u => ‖F u‖)
      (fun i => hF.aestronglyMeasurable.mul (ha i).aestronglyMeasurable)
      hF.norm (fun i => Eventually.of_forall fun u => ?_) (Eventually.of_forall fun u => ?_)
    · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hl i u)
    · have h' := tendsto_pi_nhds.mp
        (thickenedIndicator_tendsto_indicator_closure (fun i => (hr i).1) hz S) u
      rw [hS.closure_eq] at h'
      have hh := (NNReal.tendsto_coe.mpr h').const_mul (F u)
      by_cases hu : u ∈ S
      · rw [indicator_of_mem hu] at hh ⊢
        simpa only [NNReal.coe_one,mul_one] using hh
      · rw [indicator_of_notMem hu] at hh ⊢
        simpa only [NNReal.coe_zero,mul_zero] using hh
  simp only [Pi.sub_apply]
  rw [integral_sub hf.integrableOn hg.integrableOn]
  exact sub_nonpos.mpr (le_of_tendsto_of_tendsto' (ht f hf) (ht g hg) fun i => h _ (ha i) (ha' i))

variable {n k : ℕ} [NeZero n] {K L A B : ConvexBody (E n)}
  {η : Measure (U n)} [IsFiniteMeasure η] {X Y : U n → CurvatureOp n k}

theorem density_value (hn : 2 ≤ n) (hi : (interior (K : Set (E n))).Nonempty)
    (ha : (joint K).map Prod.fst ≪ η) (hx : CurvatureDensity η K A k X)
    {f : U n → ℝ} (hf : Continuous f) (v : Blade n k) :
    (∫ u, ⟪X u v,v⟫ * f u ∂η) = curvatureValue K A f v := by
  let : Nonempty (U n × E n) := ⟨(normal K 0,0)⟩
  let := joint_finite hn hi
  let g := fun z : U n × E n => f z.1 * ⟪curvature A k z.2 v,v⟫
  have hm : Measurable g :=
    (hf.measurable.comp measurable_fst).mul ((measurable_curvature_test A v).comp measurable_snd)
  obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hg : Integrable g (joint K) := (hx.test v).source.bdd_smul b
    (hf.comp (continuous_fst (Y := E n))).aestronglyMeasurable
    (Eventually.of_forall fun z => hb z.1 (mem_univ _))
  have hv := (hx.weighted measurable_fst ha (q := f) (f := fun _ => v) hg).sets univ MeasurableSet.univ
  rw [preimage_univ,setIntegral_univ,setIntegral_univ] at hv
  rw [show (∫ u, ⟪X u v,v⟫ * f u ∂η) = ∫ u, f u * ⟪X u v,v⟫ ∂η from
    integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _),hv]
  change (∫ z, g z ∂joint K) = _
  rw [joint,integral_map (ae_pair hn hi) hm.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

theorem curvature_density_order (hn : 2 ≤ n)
    (hi : (interior (K : Set (E n))).Nonempty) (hj : (interior (L : Set (E n))).Nonempty)
    (ha : (joint K).map Prod.fst ≪ η) (hb : (joint L).map Prod.fst ≪ η)
    (hx : CurvatureDensity η K A k X) (hy : CurvatureDensity η L B k Y)
    (h : ∀ f : U n → ℝ, Continuous f → (∀ u, 0 ≤ f u) →
      ∀ v : Blade n k, curvatureValue K A f v ≤ curvatureValue L B f v) :
    ∀ᵐ u ∂η, ∀ v : Blade n k, ⟪X u v,v⟫ ≤ ⟪Y u v,v⟫ := by
  have hv (v : Blade n k) : ∀ᵐ u ∂η, ⟪X u v,v⟫ ≤ ⟪Y u v,v⟫ := by
    apply ae_le_of_continuous_test (hx.test v).target (hy.test v).target
    intro f hf hp
    rw [density_value hn hi ha hx hf,density_value hn hj hb hy hf]
    exact h f hf hp v
  filter_upwards [ae_all_iff.mpr (fun i => hv (denseSeq (Blade n k) i))] with u hu
  exact isClosed_property (denseRange_denseSeq _) (isClosed_le (by fun_prop) (by fun_prop)) hu

end Dar.Boundary
