module

public import Dar.MixedDilation

@[expose] public section

/-!
# Convergence of the mixed derivatives

When one diagonal block tends to zero in the first moment and the
other is bounded there, a common dilation balances all the entries.
Apply this to differences of two localized and rescaled potentials.
-/

open MeasureTheory Set Filter Topology TauCeti SchwartzMap
open scoped ENNReal NNReal SchwartzMap

namespace Dar.MixedDerivative

variable {ι J : Type*} [Fintype J] {L : Filter ι}

theorem slow_factor (a : ι → J → ℝ≥0∞) (h : ∀ j, Tendsto (fun i => a i j) L (𝓝 0))
    (hf : ∀ i j, a i j ≠ ∞)
    {δ : ι → ℝ} (hd : ∀ i, 0 < δ i) (hl : Tendsto δ L (𝓝 0)) :
    ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧ Tendsto r L (𝓝 0) ∧
      ∀ j, Tendsto (fun i => ENNReal.ofReal (r i)⁻¹ * a i j) L (𝓝 0) := by
  let s := fun i => δ i + ∑ j, (a i j).toReal
  have hs (i) : 0 < s i := add_pos_of_pos_of_nonneg (hd i)
    (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  have hsum : Tendsto s L (𝓝 0) := by
    have he (j : J) : Tendsto (fun i => (a i j).toReal) L (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h j)
    simpa [s] using hl.add (tendsto_finsetSum Finset.univ fun j _ => he j)
  have hr : Tendsto (fun i => Real.sqrt (s i)) L (𝓝 0) := by simpa using hsum.sqrt
  refine ⟨_,fun i => Real.sqrt_pos.mpr (hs i),hr,?_⟩
  intro j
  have hv : Tendsto (fun i => ENNReal.ofReal (Real.sqrt (s i))) L (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv (fun _ => zero_le)
  intro i
  change ENNReal.ofReal (Real.sqrt (s i))⁻¹ * a i j ≤ ENNReal.ofReal (Real.sqrt (s i))
  rw [← ENNReal.ofReal_toReal (hf i j),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr (hs i)),← sq,Real.sq_sqrt (hs i).le]
  exact (Finset.single_le_sum (f := fun j => (a i j).toReal)
    (fun j _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left (hd i).le)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

omit [Nontrivial E] in
theorem finite_entry (u : 𝓢(E, ℂ)) (v w : E) :
    (∫⁻ x, ‖entry v w u x‖ₑ) ≠ ∞ := by
  rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
  unfold entry
  rw [eLpNorm_congr_ae (SchwartzMap.coeFn_toLp _ _ _)]
  exact (SchwartzMap.memLp _ _ _).eLpNorm_ne_top

theorem mixed_limit (B : OrthonormalBasis J ℝ E) (S : Set J)
    {v w : J} (hv : v ∈ S) (hw : w ∉ S) {δ : ι → ℝ} (hd : ∀ i, 0 < δ i)
    (hl : Tendsto δ L (𝓝 0)) (u : ι → 𝓢(E, ℂ))
    {M : ℝ} (hu : ∀ i, ‖entry (B v) (B w) (u i)‖ ≤ M)
    (h₁ : ∀ j ∈ S, Tendsto (fun i => ∫⁻ x, ‖entry (B j) (B v) (u i) x‖ₑ) L (𝓝 0))
    (h₂ : ∀ j ∉ S, ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ i, (∫⁻ x, ‖entry (B j) (B w) (u i) x‖ₑ) ≤ C) :
    Tendsto (fun i => eLpNorm (entry (B v) (B w) (u i)) (3/2) volume) L (𝓝 0) := by
  classical
  let a := fun i (j : S) => ∫⁻ x, ‖entry (B j.val) (B v) (u i) x‖ₑ
  obtain ⟨r,hr,hr',ht⟩ := slow_factor a (fun j => h₁ j.val j.property)
    (fun i j => finite_entry _ _ _) hd hl
  apply balanced B S hv hw u hu (t := fun i => (r i)⁻¹) (fun i => inv_pos.mpr (hr i))
    (fun j hj => ht ⟨j,hj⟩)
  intro j hj
  obtain ⟨C,hC,hc⟩ := h₂ j hj
  have hlim : Tendsto (fun i => ENNReal.ofReal (r i) * C) L (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hr') (Or.inr hC)
  simp only [inv_inv]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) (fun i => mul_le_mul_of_nonneg_left (hc i) zero_le)

end Dar.MixedDerivative
