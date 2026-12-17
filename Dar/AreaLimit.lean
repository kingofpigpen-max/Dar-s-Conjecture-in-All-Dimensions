module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section

/-!
# From common discrete approximations to a density inequality

Let X,Y,T be finite measures on a compact metric space. The inequality
for the atoms of the approximations yields a lower bound by a single
measure pushed forward by the discretization maps. On each fiber this
follows from Minkowski's integral inequality for the jth roots of the
two densities. The maps converge pointwise to the identity, so the
inequality survives weak convergence. Atoms added to restore balance
need no special treatment, since the hypothesis is one-sided.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal CompactlySupported

namespace Dar
namespace AreaLimit

variable {α : Type*} [MeasurableSpace α]
variable {j : ℕ} {X Y T Z : Measure α}

/-- The proposed lower bound for the density of T with respect to Z. -/
noncomputable def density (j : ℕ) (X Y Z : Measure α) (u : α) : ℝ≥0∞ :=
  ((X.rnDeriv Z u) ^ (j : ℝ)⁻¹ + (Y.rnDeriv Z u) ^ (j : ℝ)⁻¹) ^ j

private theorem density_measurable : Measurable (density j X Y Z) :=
  (((Measure.measurable_rnDeriv _ _).pow_const _).add
    ((Measure.measurable_rnDeriv _ _).pow_const _)).pow_const _

private theorem density_apply_le [IsFiniteMeasure X] [IsFiniteMeasure Y] [IsFiniteMeasure Z]
    (hj : 1 ≤ j) (hx : X ≪ Z) (hy : Y ≪ Z) {s : Set α} (hs : MeasurableSet s) :
    Z.withDensity (density j X Y Z) s ≤ ((X s) ^ (j : ℝ)⁻¹ + (Y s) ^ (j : ℝ)⁻¹) ^ j := by
  have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hj₀ : j ≠ 0 := Nat.ne_of_gt hj
  let a := fun u => (X.rnDeriv Z u) ^ (j : ℝ)⁻¹
  let b := fun u => (Y.rnDeriv Z u) ^ (j : ℝ)⁻¹
  have ha : Measurable a := (Measure.measurable_rnDeriv _ _).pow_const _
  have hb : Measurable b := (Measure.measurable_rnDeriv _ _).pow_const _
  have hm := ENNReal.lintegral_Lp_add_le (μ := Z.restrict s)
    ha.aemeasurable hb.aemeasurable hj'
  simp only [Pi.add_apply, a, b, ENNReal.rpow_natCast, ENNReal.rpow_inv_natCast_pow hj₀,
    Measure.setLIntegral_rnDeriv hx, Measure.setLIntegral_rnDeriv hy, one_div] at hm
  have hp := pow_le_pow_left₀ zero_le hm j
  rw [ENNReal.rpow_inv_natCast_pow hj₀] at hp
  rw [withDensity_apply _ hs]
  exact hp

private theorem density_finite [IsFiniteMeasure X] [IsFiniteMeasure Y] [IsFiniteMeasure Z]
    (hj : 1 ≤ j) (hx : X ≪ Z) (hy : Y ≪ Z) :
    IsFiniteMeasure (Z.withDensity (density j X Y Z)) := by
  refine ⟨(density_apply_le hj hx hy MeasurableSet.univ).trans_lt ?_⟩
  have hx' : X univ ^ (j : ℝ)⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  have hy' : Y univ ^ (j : ℝ)⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  exact ENNReal.pow_lt_top (ENNReal.add_ne_top.mpr ⟨hx',hy'⟩).lt_top

variable [MetricSpace α] [CompactSpace α] [BorelSpace α]

-- Only values on a finite image are needed to compare the two measures.
private theorem map_le_of_atoms {R : Measure α} {f : α → α} {F : Finset α}
    (hf : Measurable f) (hr : ∀ u, f u ∈ F)
    (hat : ∀ v ∈ F, R (f ⁻¹' {v}) ≤ T {v}) : R.map f ≤ T := by
  classical
  apply Measure.le_iff.mpr
  intro s hs
  let A := F.filter (· ∈ s)
  have hA : (A : Set α) ⊆ s := fun _ hv => (Finset.mem_filter.mp hv).2
  have hpre : f ⁻¹' s ⊆ f ⁻¹' (A : Set α) := fun u hu => Finset.mem_filter.mpr ⟨hr u,hu⟩
  have hsum (M : Measure α) : M (A : Set α) = ∑ v ∈ A, M {v} := by
    have hd : (A : Set α).PairwiseDisjoint (fun v => ({v} : Set α)) :=
      fun _ _ _ _ hv => disjoint_singleton.mpr hv
    have he : (⋃ v ∈ A, ({v} : Set α)) = A := by ext; simp
    exact (congrArg M he.symm).trans (measure_biUnion_finset hd fun _ _ => measurableSet_singleton _)
  refine le_trans ?_ (measure_mono hA)
  calc
    R.map f s ≤ R.map f (A : Set α) := by
      rw [Measure.map_apply hf hs, Measure.map_apply hf A.measurableSet]
      exact measure_mono hpre
    _ ≤ T (A : Set α) := by
      rw [hsum, hsum]
      refine Finset.sum_le_sum fun v hv => ?_
      rw [Measure.map_apply hf (measurableSet_singleton _)]
      exact hat v (Finset.mem_filter.mp hv).1

private theorem map_density_le [IsFiniteMeasure X] [IsFiniteMeasure Y] [IsFiniteMeasure T]
    [IsFiniteMeasure Z] (hj : 1 ≤ j) (hx : X ≪ Z) (hy : Y ≪ Z)
    {f : α → α} {F : Finset α} (hf : Measurable f) (hr : ∀ u, f u ∈ F)
    (hat : ∀ v ∈ F, (X.real (f ⁻¹' {v}) ^ (j : ℝ)⁻¹ + Y.real (f ⁻¹' {v}) ^ (j : ℝ)⁻¹) ^ j ≤
      T.real {v}) : (Z.withDensity (density j X Y Z)).map f ≤ T := by
  refine map_le_of_atoms hf hr fun v hv => ?_
  let s := f ⁻¹' ({v} : Set α)
  have hx' : X s ^ (j : ℝ)⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  have hy' : Y s ^ (j : ℝ)⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  have hs : MeasurableSet s := hf (measurableSet_singleton v)
  refine (density_apply_le hj hx hy hs).trans ?_
  apply (ENNReal.toReal_le_toReal
    (ENNReal.pow_lt_top (ENNReal.add_ne_top.mpr ⟨hx',hy'⟩).lt_top).ne (measure_ne_top _ _)).mp
  rw [ENNReal.toReal_pow, ENNReal.toReal_add hx' hy', ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow]
  exact hat v hv

-- The difference of the two integration functionals is positive.
-- Representing it by a measure gives domination on all Borel sets.
private noncomputable def functional (M : Measure α) [IsFiniteMeasure M] :
    C_c(α, ℝ) →ₗ[ℝ] ℝ where
  toFun g := ∫ u, g u ∂M
  map_add' f g := integral_add f.integrable g.integrable
  map_smul' c f := integral_const_mul c f

private theorem le_of_tests {R : Measure α} [IsFiniteMeasure R] [IsFiniteMeasure T]
    (h : ∀ g : α → ℝ, Continuous g → 0 ≤ g → (∫ u, g u ∂R) ≤ ∫ u, g u ∂T) : R ≤ T := by
  let F := functional T - functional R
  have hF : ∀ g, 0 ≤ g → 0 ≤ F g :=
    fun g hg => sub_nonneg.mpr (h g g.continuous hg)
  let F' := PositiveLinearMap.mk₀ F hF
  let Q := RealRMK.rieszMeasure F'
  have he : Q + R = T := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro g
    have hq : (∫ u, g u ∂Q) = (∫ u, g u ∂T) - ∫ u, g u ∂R :=
      RealRMK.integral_rieszMeasure F' g
    rw [integral_add_measure g.integrable g.integrable, hq, sub_add_cancel]
  exact (Measure.le_add_left le_rfl).trans_eq he

private theorem weak_le {R : Measure α} [IsFiniteMeasure R] [IsFiniteMeasure T]
    (Ti : ℕ → Measure α) [∀ i, IsFiniteMeasure (Ti i)] (f : ℕ → α → α)
    (hf : ∀ i, Measurable (f i)) (hc : ∀ u, Tendsto (fun i => f i u) atTop (𝓝 u))
    (ht : ∀ g : α → ℝ, Continuous g → 0 ≤ g →
      Tendsto (fun i => ∫ u, g u ∂Ti i) atTop (𝓝 (∫ u, g u ∂T)))
    (hm : ∀ i, R.map (f i) ≤ Ti i) : R ≤ T := by
  apply le_of_tests
  intro g hg hg₀
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hlim : Tendsto (fun i => ∫ u, g (f i u) ∂R) atTop (𝓝 (∫ u, g u ∂R)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun i => (hg.measurable.comp (hf i)).aestronglyMeasurable) (integrable_const C)
      (fun i => Eventually.of_forall fun u => hC _ (mem_univ _)) ?_
    exact Eventually.of_forall fun u => (hg.tendsto u).comp (hc u)
  refine le_of_tendsto_of_tendsto hlim (ht g hg hg₀) (Eventually.of_forall fun i => ?_)
  change (∫ u, g (f i u) ∂R) ≤ ∫ u, g u ∂Ti i
  rw [← integral_map (hf i).aemeasurable hg.aestronglyMeasurable]
  exact integral_mono_measure (hm i) (Eventually.of_forall hg₀)
    (hg.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact)

end AreaLimit

open AreaLimit

variable {α : Type*} [MetricSpace α] [CompactSpace α] [MeasurableSpace α] [BorelSpace α]

/-- The density form of the atomic estimate for a common discretization.
The finite reference measure Z may be any measure dominating X, Y and T.
Only pointwise convergence of the discretizations is required. -/
theorem area_density_limit {j : ℕ} (hj : 1 ≤ j) (X Y T Z : Measure α)
    [IsFiniteMeasure X] [IsFiniteMeasure Y] [IsFiniteMeasure T] [IsFiniteMeasure Z]
    (hx : X ≪ Z) (hy : Y ≪ Z) (hT : T ≪ Z)
    (Ti : ℕ → Measure α) [∀ i, IsFiniteMeasure (Ti i)]
    (f : ℕ → α → α) (F : ℕ → Finset α)
    (hf : ∀ i, Measurable (f i)) (hr : ∀ i u, f i u ∈ F i)
    (hc : ∀ u, Tendsto (fun i => f i u) atTop (𝓝 u))
    (ht : ∀ g : α → ℝ, Continuous g → 0 ≤ g →
      Tendsto (fun i => ∫ u, g u ∂Ti i) atTop (𝓝 (∫ u, g u ∂T)))
    (hat : ∀ i v, v ∈ F i →
      (X.real (f i ⁻¹' {v}) ^ (j : ℝ)⁻¹ + Y.real (f i ⁻¹' {v}) ^ (j : ℝ)⁻¹) ^ j ≤
        (Ti i).real {v}) :
    ∀ᵐ u ∂Z, ((X.rnDeriv Z u).toReal ^ (j : ℝ)⁻¹ + (Y.rnDeriv Z u).toReal ^ (j : ℝ)⁻¹) ^ j ≤
      (T.rnDeriv Z u).toReal := by
  have := density_finite hj hx hy
  have hm : Z.withDensity (density j X Y Z) ≤ T :=
    weak_le Ti f hf hc ht (fun i => map_density_le hj hx hy (hf i) (hr i) (hat i))
  have hd : density j X Y Z ≤ᵐ[Z] T.rnDeriv Z := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite density_measurable
    intro s hs _
    rw [← withDensity_apply _ hs, Measure.setLIntegral_rnDeriv hT]
    exact hm s
  filter_upwards [hd, Measure.rnDeriv_lt_top X Z, Measure.rnDeriv_lt_top Y Z,
    Measure.rnDeriv_lt_top T Z] with u hu hxu hyu htu
  have hx' : X.rnDeriv Z u ^ (j : ℝ)⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hxu.ne
  have hy' : Y.rnDeriv Z u ^ (j : ℝ)⁻¹ ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hyu.ne
  have hle := ENNReal.toReal_mono htu.ne hu
  unfold density at hle
  rwa [ENNReal.toReal_pow, ENNReal.toReal_add hx' hy', ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow] at hle

/-- An almost-everywhere comparison relative to a common reference
measure gives the same comparison of the measures. -/
theorem density_to_measure {α : Type*} [MeasurableSpace α] {X Y Z : Measure α}
    [IsFiniteMeasure X] [IsFiniteMeasure Y] [IsFiniteMeasure Z] (hx : X ≪ Z) (hy : Y ≪ Z)
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ᵐ u ∂Z, (X.rnDeriv Z u).toReal ≤ r * (Y.rnDeriv Z u).toReal) :
    X ≤ ENNReal.ofReal r • Y := by
  apply Measure.le_iff.mpr
  intro s _
  have hi : Integrable (fun u => (X.rnDeriv Z u).toReal) (Z.restrict s) :=
    Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _)
  have hj : Integrable (fun u => (Y.rnDeriv Z u).toReal) (Z.restrict s) :=
    Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _)
  have hle := integral_mono_ae hi (hj.const_mul r) (ae_restrict_of_ae h)
  rw [integral_const_mul, Measure.setIntegral_toReal_rnDeriv hx s,
    Measure.setIntegral_toReal_rnDeriv hy s] at hle
  rw [smul_apply, smul_eq_mul]
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr]
  exact hle

end Dar
