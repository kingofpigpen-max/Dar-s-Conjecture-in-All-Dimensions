module

public import Dar.FieldPairLimit

@[expose] public section

/-!
# Simultaneous approximation of the two costs on a fixed body
-/

open Set Metric ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Topology
open scoped RealInnerProductSpace Pointwise Manifold

namespace Dar.Boundary.Smoothing
open Competitor Vanishing

noncomputable section

variable {n k : ℕ} [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]
  {A : Opens (U n)} {J : Set (U n)} {q : U n → ℝ}
  {s : ℝ} {Y : ConvexBody (E n)} {X : ℕ → ConvexBody (E n)} {t : ℕ → ℝ}
  {η ξ : ℕ → closedForms (𝓡 (n-1)) A k} {v w : U n → Blade n k}

def tolerance (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)

theorem tolerance_pos (i : ℕ) : 0 < tolerance i := by unfold tolerance; positivity

theorem tolerance_zero : Tendsto tolerance atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem choose_close (a : Weight A J q) (hk : 1 ≤ k) (hn : 2 ≤ n) (hs : 0 < s)
    (hi : (interior (↑(Y+s • unitBall n) : Set (E n))).Nonempty)
    (η ξ : closedForms (𝓡 (n-1)) A k) {ε : ℝ} (hε : 0 < ε)
    (hp : ∀ δ : ℝ, 0 < δ → ∃ θ : closedForms (𝓡 (n-1)) A k,
      periods (𝓡 (n-1)) A hk θ = periods (𝓡 (n-1)) A hk η ∧
      ∀ u ∈ J, ‖normalVector θ u - w u‖ ≤ δ) (i : ℕ) :
    ∃ θ : closedForms (𝓡 (n-1)) A k,
      periods (𝓡 (n-1)) A hk θ = periods (𝓡 (n-1)) A hk η ∧
      (∀ u ∈ J, ‖normalVector θ u - w u‖ ≤ tolerance i) ∧
      action (Y+s • unitBall n) Y q univ (normalVector θ) ≤
        action (Y+s • unitBall n) Y q univ w + 1 ∧
      (∫ z, mixed Y q θ ξ z ∂joint (Y+s • unitBall n)) ≤
        (∫ z, q z.1 * ⟪curvature Y k z.2 (w z.1),normalVector ξ z.1⟫
          ∂joint (Y+s • unitBall n)) + ε := by
  choose θ he hd using fun j => hp _ (tolerance_pos j)
  have ht (u) (hu : u ∈ J) :
      Tendsto (fun j => normalVector (θ j) u) atTop (𝓝 (w u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun j => hd j u hu) tolerance_zero
  obtain ⟨B,hB⟩ := a.compact.exists_bound_of_continuousOn
    ((normalVector_continuous (θ 0)).mono a.sub)
  have hb (j) (u) (hu : u ∈ J) : ‖normalVector (θ j) u‖ ≤ 1+(tolerance 0+B) := by
    have hw : ‖w u‖ ≤ tolerance 0 + B := by
      apply (norm_le_norm_sub_add _ (normalVector (θ 0) u)).trans
      rw [norm_sub_rev]
      exact add_le_add (hd 0 u hu) (hB u hu)
    have hj : tolerance j ≤ 1 := div_le_self zero_le_one (le_add_of_nonneg_left (by positivity))
    exact (norm_le_norm_sub_add _ (w u)).trans (add_le_add ((hd j u hu).trans hj) hw)
  obtain ⟨h₁,h₂⟩ := pair_fixed a.compact a.sub a.continuous a.zero hn hs hi hb ht ξ
  obtain ⟨j,hj,hj₁,hj₂⟩ := ((tolerance_zero.eventually (gt_mem_nhds (tolerance_pos i))).and
    ((h₁.eventually (gt_mem_nhds (lt_add_of_pos_right _ one_pos))).and
      (h₂.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))))).exists
  exact ⟨θ j,he j,fun u hu => (hd j u hu).trans hj.le,hj₁.le,hj₂.le⟩

end
end Dar.Boundary.Smoothing
