module

public import Dar.Model
public import Mathlib.MeasureTheory.Function.SimpleFuncDense

@[expose] public section

/-!
# Simultaneous discretization of spherical measures

Send each point to a nearest point of the first i+1 terms of a fixed
dense sequence. The rule is independent of the measure. To restore
the spanning and balance conditions, add a vanishing amount of mass
on a basis, followed by a single atom cancelling the first moment.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace NNReal

namespace Dar.Sampling
open Competitor

variable {n : ℕ}

private noncomputable def point (i : Fin n) : U n :=
  ⟨EuclideanSpace.single i 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩

private noncomputable def basis (n : ℕ) : Measure (U n) :=
  ∑ i : Fin n, Measure.dirac (point i)

private instance : IsFiniteMeasure (basis n) := by unfold basis; infer_instance

private theorem dirac_fin (u : U n) : (Measure.dirac u).support.Finite := by
  refine (finite_singleton u).subset (Measure.support_subset_of_isClosed isClosed_singleton ?_)
  simp

private theorem basis_finite (n : ℕ) : (basis n).support.Finite := by
  classical
  have aux (s : Finset (Fin n)) : (∑ i ∈ s, Measure.dirac (point i)).support.Finite := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Measure.support_add]
      exact (dirac_fin _).union ih
  exact aux _

private theorem basis_spans (v : U n) : basis n {u | ⟪u.val,v.val⟫ ≠ 0} ≠ 0 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i : Fin n, v.val i ≠ 0 := by
    by_contra! h
    have hz : v.val = 0 := by ext i; exact h i
    have := mem_sphere_zero_iff_norm.mp v.property
    simp [hz] at this
  have hmem : point i ∈ {u : U n | ⟪u.val,v.val⟫ ≠ 0} := by
    simp [point, EuclideanSpace.inner_single_left, hi]
  have hle : Measure.dirac (point i) ≤ basis n :=
    Finset.single_le_sum (f := fun i => Measure.dirac (point i)) (fun _ _ => bot_le)
      (Finset.mem_univ _)
  exact ne_of_gt ((Measure.dirac_apply_of_mem hmem).symm ▸
    (show 0 < (1 : ENNReal) from zero_lt_one) |>.trans_le (hle _))

private theorem int {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : U n → F} (hf : Continuous f) (σ : Measure (U n)) [IsFiniteMeasure σ] :
    Integrable f σ :=
  hf.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

private theorem mapped_limit {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : U n → F} (hf : Continuous f) (σ : Measure (U n)) [IsFiniteMeasure σ]
    (a : ℕ → SimpleFunc (U n) (U n)) (ha : ∀ u, Tendsto (fun i => a i u) atTop (𝓝 u)) :
    Tendsto (fun i => ∫ u, f u ∂(σ.map (a i))) atTop (𝓝 (∫ u, f u ∂σ)) := by
  obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have he (i : ℕ) : (∫ u, f u ∂(σ.map (a i))) = ∫ u, f (a i u) ∂σ :=
    integral_map (a i).measurable.aemeasurable hf.aestronglyMeasurable
  simp_rw [he]
  exact tendsto_integral_of_dominated_convergence (fun _ => b)
    (fun i => (hf.stronglyMeasurable.comp_measurable (a i).measurable).aestronglyMeasurable)
    (integrable_const _) (fun i => Eventually.of_forall fun u => hb _ (mem_univ _))
    (Eventually.of_forall fun u => (hf.tendsto u).comp (ha u))

private theorem finite_smul {σ : Measure (U n)} (h : σ.support.Finite) (c : ℝ≥0) :
    (c • σ).support.Finite := by
  apply h.subset
  apply Measure.support_subset_of_isClosed Measure.isClosed_support
  rw [mem_ae_iff,smul_apply,Measure.measure_compl_support,smul_zero]

private theorem cancellation (v : E n) [Nonempty (U n)] :
    ∃ u : U n, ‖v‖ • u.val = -v := by
  by_cases h : -v = 0
  · exact ⟨Classical.arbitrary _,by simp [neg_eq_zero.mp h]⟩
  refine ⟨⟨NormedSpace.normalize (-v),mem_sphere_zero_iff_norm.mpr ?_⟩,?_⟩
  · exact NormedSpace.norm_normalize_eq_one_iff.mpr h
  · simpa only [norm_neg] using NormedSpace.norm_smul_normalize (-v)


/-- A common rule for distributing the mass of any finite number of
spherical measures among the same finite sets of directions. -/
theorem grid (hn : 0 < n) :
    ∃ a : ℕ → SimpleFunc (U n) (U n), ∀ u, Tendsto (fun i => a i u) atTop (𝓝 u) := by
  let : Nonempty (U n) := ⟨point ⟨0,hn⟩⟩
  exact ⟨SimpleFunc.nearestPt (TopologicalSpace.denseSeq _),
    fun u => SimpleFunc.tendsto_nearestPt (TopologicalSpace.denseRange_denseSeq _ u)⟩

private noncomputable def eps (i : ℕ) : ℝ≥0 := ⟨1 / ((i:ℝ)+1), by positivity⟩

private theorem eps_limit : Tendsto (fun i => (eps i : ℝ)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The corrective masses can be chosen nonnegative. Consequently the
resulting discrete measure dominates the image of the original one. -/
theorem discretize (hn : 0 < n) (σ : Measure (U n)) [IsFiniteMeasure σ]
    (hσ : (∫ u : U n, (u : E n) ∂σ) = 0)
    (a : ℕ → SimpleFunc (U n) (U n)) (ha : ∀ u, Tendsto (fun i => a i u) atTop (𝓝 u)) :
    ∃ τ : ℕ → Measure (U n), (∀ i, IsFiniteMeasure (τ i)) ∧
      (∀ i, (τ i).support.Finite) ∧ (∀ i, (∫ u : U n, (u : E n) ∂τ i) = 0) ∧
      (∀ i (v : U n), τ i {u | ⟪u.val,v.val⟫ ≠ 0} ≠ 0) ∧
      (∀ f : U n → ℝ, Continuous f → Tendsto (fun i => ∫ u, f u ∂τ i) atTop (𝓝 (∫ u, f u ∂σ))) ∧
      ∀ i, σ.map (a i) ≤ τ i := by
  classical
  let : Nonempty (U n) := ⟨point ⟨0,hn⟩⟩
  let b (i : ℕ) := σ.map (a i) + eps i • basis n
  have blim {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : U n → F} (hf : Continuous f) :
      Tendsto (fun i => ∫ u, f u ∂b i) atTop (𝓝 (∫ u, f u ∂σ)) := by
    have hh := (mapped_limit hf σ a ha).add (eps_limit.smul (tendsto_const_nhds
      (x := ∫ u, f u ∂basis n)))
    rw [zero_smul,add_zero] at hh
    refine hh.congr' (Eventually.of_forall fun i => ?_)
    dsimp only [b]
    rw [integral_add_measure (int hf _) (int hf _), integral_smul_nnreal_measure]
    rfl
  let v (i : ℕ) := ∫ u : U n, (u : E n) ∂b i
  have hv : Tendsto v atTop (𝓝 0) := hσ ▸ blim continuous_subtype_val
  choose u hu using fun i => cancellation (v i)
  let c (i : ℕ) : ℝ≥0 := ⟨‖v i‖, norm_nonneg _⟩
  let τ (i : ℕ) := b i + c i • Measure.dirac (u i)
  refine ⟨τ, fun i => by unfold τ b; infer_instance, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hm : (σ.map (a i)).support.Finite := by
      apply (a i).finite_range.subset
      apply Measure.support_subset_of_isClosed (a i).finite_range.isClosed
      rw [mem_ae_iff, Measure.map_apply (a i).measurable
        (a i).finite_range.measurableSet.compl, preimage_compl, preimage_range, compl_univ,
        measure_empty]
    unfold τ b
    rw [Measure.support_add,Measure.support_add]
    exact (hm.union (finite_smul (basis_finite n) _)).union (finite_smul
      (dirac_fin _) _)
  · intro i
    unfold τ
    rw [integral_add_measure (int continuous_subtype_val _) (int continuous_subtype_val _),
      integral_smul_nnreal_measure,integral_dirac]
    exact (congrArg (v i + ·) (hu i)).trans (add_neg_cancel _)
  · intro i y
    let A := {u : U n | ⟪u.val,y.val⟫ ≠ 0}
    have hpos : 0 < (eps i • basis n) A := by
      rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
      have he : 0 < eps i := by change 0 < (1:ℝ)/((i:ℝ)+1); positivity
      exact ENNReal.mul_pos (by positivity) (basis_spans y)
    have hle : eps i • basis n ≤ τ i :=
      fun s => by unfold τ b; rw [add_apply,add_apply]; exact le_trans le_add_self le_self_add
    exact (hpos.trans_le (hle _)).ne'
  · intro f hf
    have hv' : Tendsto (fun i => ‖v i‖) atTop (𝓝 0) := by simpa using hv.norm
    obtain ⟨d,hd⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    have h₀ : Tendsto (fun i => ‖v i‖ * f (u i)) atTop (𝓝 0) := by
      apply squeeze_zero_norm (fun i => ?_) (show Tendsto (fun i => ‖v i‖ * d) atTop (𝓝 0)
        by simpa using hv'.mul_const d)
      rw [norm_mul, norm_norm]
      exact mul_le_mul_of_nonneg_left (hd _ (mem_univ _)) (norm_nonneg _)
    have h := (blim hf).add h₀
    rw [add_zero] at h
    refine h.congr' (Eventually.of_forall fun i => ?_)
    dsimp only [τ]
    conv_rhs => rw [integral_add_measure (int hf (b i)) (int hf _),integral_smul_nnreal_measure,integral_dirac]
    rfl
  · intro i s
    unfold τ b
    rw [add_apply,add_apply]
    exact le_trans le_self_add le_self_add

end Dar.Sampling
