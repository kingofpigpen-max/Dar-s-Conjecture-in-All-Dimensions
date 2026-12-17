module

public import Dar.TestUniform

@[expose] public section

/-!
# Passing to coordinates of smooth tests
-/

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Dar.Gibbs.Test
open Competitor

noncomputable section

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U B : Set (E n)} {f : E n → V} {C : ℝ}

open Module

theorem coordinates [FiniteDimensional ℝ V] {ι : Type} [Fintype ι]
    (b : Basis ι ℝ V) {M : ℝ} (hM : 0 < M) :
    ∃ N : ℝ, 0 < N ∧ ∀ (g : E n → V), ContDiff ℝ ∞ g → (∀ y, ‖fderiv ℝ g y‖ ≤ M) →
      ∃ w : ι → E n → ℝ, (∀ j, ContDiff ℝ ∞ (w j) ∧ tsupport (w j) ⊆ tsupport g ∧
        ∀ y, ‖fderiv ℝ (w j) y‖ ≤ N) ∧ ∀ y, ∑ j, w j y • b j = g y := by
  let T (j : ι) := (b.coord j).toContinuousLinearMap
  obtain ⟨C,hC,hc⟩ := (finite_range T).isCompact.isBounded.exists_pos_norm_le
  refine ⟨C*M,mul_pos hC hM,fun g hg hd => ⟨fun j => T j ∘ g,?_,?_⟩⟩
  · intro j
    refine ⟨(T j).contDiff.comp hg,closure_mono ?_,?_⟩
    · intro y hy
      exact fun he => hy (by change T j (g y) = 0; rw [he,map_zero])
    · intro y
      rw [fderiv_comp _ (T j).differentiableAt (hg.differentiable (by simp) _),
        (T j).hasFDerivAt.fderiv]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hc _ (mem_range_self j)) (hd y) (norm_nonneg _) hC.le)
  · intro y
    exact b.sum_repr _

end
end Dar.Gibbs.Test
