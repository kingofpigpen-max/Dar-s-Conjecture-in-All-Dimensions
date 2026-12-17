module

public import Dar.MixedTest

@[expose] public section

open Set MeasureTheory Filter Topology ContinuousLinearMap TauCeti SchwartzMap
open scoped RealInnerProductSpace Convolution ENNReal NNReal SchwartzMap LineDeriv ContDiff

namespace Dar.MixedDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-!
# Convergence for localized potentials with Lipschitz gradient

Choose one smoothing radius per potential. It costs an arbitrarily
small error on the mixed derivative. The two pure blocks are controlled
at every radius by the original first moments.
-/

namespace Localized

variable {u : E → ℝ}

theorem exists_test (h : Localized u) (v w : E) {δ : ℝ} (hd : 0 < δ) :
    ∃ ρ : ContDiffBump (0 : E), eLpNorm (partial₂ u v w) (3/2) volume ≤
      eLpNorm (entry v w (h.test ρ)) (3/2) volume + ENNReal.ofReal δ := by
  obtain ⟨r,_,hr,hz⟩ := exists_seq_strictAnti_tendsto' (show (0:ℝ) < 1 by norm_num)
  let ρ (i : ℕ) : ContDiffBump (0 : E) :=
    ⟨r i / 2,r i,half_pos (hr i).1,half_lt_self (hr i).1⟩
  have hp : (1:ℝ≥0∞) ≤ 3/2 := by
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    norm_num
  let : Fact ((1:ℝ≥0∞) ≤ 3/2) := ⟨hp⟩
  have he := tendsto_eLpNorm_normed_convolution_sub (phi := ρ)
    (ENNReal.div_ne_top (by norm_num) (by norm_num)) hz (h.mem v w (3/2))
  obtain ⟨i,hi⟩ := (he.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hd))).exists
  refine ⟨ρ i,?_⟩
  rw [h.test_norm]
  let g := smoothen (ρ i) (partial₂ u v w)
  calc
    _ = eLpNorm (g - (g - partial₂ u v w)) (3/2) volume := by rw [sub_sub_cancel]
    _ ≤ _ := (eLpNorm_sub_le hp).trans (add_le_add le_rfl hi.le)

theorem test_first_moment (h : Localized u) (ρ : ContDiffBump (0 : E)) (v w : E) :
    (∫⁻ x, ‖entry v w (h.test ρ) x‖ₑ) ≤ eLpNorm (partial₂ u v w) 1 volume := by
  rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
  exact h.test_bound ρ v w ENNReal.one_ne_top

end Localized

variable {J ι : Type*} [Fintype J] [Nontrivial E] {L : Filter ι}

theorem localized_limit (B : OrthonormalBasis J ℝ E) (S : Set J)
    {v w : J} (hv : v ∈ S) (hw : w ∉ S) {δ : ι → ℝ} (hd : ∀ i, 0 < δ i)
    (hl : Tendsto δ L (𝓝 0)) {u : ι → E → ℝ} (h : ∀ i, Localized (u i))
    {M : ℝ} (hu : ∀ i, eLpNorm (partial₂ (u i) (B v) (B w)) 2 volume ≤ ENNReal.ofReal M)
    (h₁ : ∀ j ∈ S, Tendsto (fun i => eLpNorm (partial₂ (u i) (B j) (B v)) 1 volume) L (𝓝 0))
    (h₂ : ∀ j ∉ S, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ i, eLpNorm (partial₂ (u i) (B j) (B w)) 1 volume ≤ C) :
    Tendsto (fun i => eLpNorm (partial₂ (u i) (B v) (B w)) (3/2) volume) L (𝓝 0) := by
  choose ρ he using fun i => (h i).exists_test (B v) (B w) (hd i)
  let g := fun i => (h i).test (ρ i)
  have hb (i) : ‖entry (B v) (B w) (g i)‖ ≤ (ENNReal.ofReal M).toReal := by
    rw [← toReal_eNorm,Lp.eNorm_def]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (((h i).test_bound (ρ i) (B v) (B w) (p := 2) ENNReal.ofNat_ne_top).trans (hu i))
  have ht : Tendsto (fun i => eLpNorm (entry (B v) (B w) (g i)) (3/2) volume) L (𝓝 0) := by
    apply mixed_limit B S hv hw hd hl g hb
    · intro j hj
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h₁ j hj)
        (fun _ => zero_le) fun i => (h i).test_first_moment (ρ i) _ _
    · intro j hj
      obtain ⟨C,hC,hc⟩ := h₂ j hj
      exact ⟨C,hC,fun i => ((h i).test_first_moment (ρ i) _ _).trans (hc i)⟩
  have ht' : Tendsto (fun i => ENNReal.ofReal (δ i)) L (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ht.add ht') (fun _ => zero_le) he

end Dar.MixedDerivative
