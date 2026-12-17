module

public import Dar.SupportErosion

@[expose] public section

/-!
# Comparison by erosion and weak lower stability
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti
open scoped RealInnerProductSpace Pointwise ENNReal Manifold
namespace Dar.Boundary.Smoothing
open Competitor Vanishing Forms.Projective.Pole

variable {m : ℕ} [Fact (finrank ℝ (E (m+1+1)) = m+1+1)]
  {o : Orientation ℝ (E (m+1+1)) (Fin (m+1+1))}
  {H Z B C : ConvexBody (E (m+1+1))} {s t : ℝ}

local instance : Fact (finrank ℝ (E (m+1+1)) = (m+1+1)-1+1) :=
  ⟨by rw [finrank_euclideanSpace,Fintype.card_fin]; omega⟩

set_option maxHeartbeats 1000000 in
theorem local_comparison (h : SmoothEstimate o)
    (hs : 0 < s) (hH : H = B+s • unitBall (m+1+1)) (ht : 0 < t)
    (hZ : Z = C+t • unitBall (m+1+1)) (hi : (0 : E (m+1+1)) ∈ interior (H : Set _))
    (hl : LowerStable Z C t) : LocalComparison H Z B C := by
  intro A hA k hk hk' φ S hS hp δ hδ
  obtain _ | k := k
  · omega
  let M := minimum Z C (gap H Z) S (Nat.succ_pos k) φ
  by_cases hz : M = 0
  · exact ⟨S,hS,Subset.rfl,hp,fun _ _ => hz.trans_le bot_le⟩
  have hm : M ≠ ⊤ := by
    obtain ⟨η,hη⟩ := periods_surjective (𝓡 (m+1)) A (Nat.succ_pos k) φ
    refine ne_of_lt ((iInf_le _ ⟨η,hη⟩).trans_lt ENNReal.ofReal_lt_top)
  have hp' := ENNReal.toReal_pos hz hm
  let b := M.toReal / (1+δ)
  have hb : 0 < b := div_pos hp' (by positivity)
  have hb' : ENNReal.ofReal b < M := by
    refine lt_of_lt_of_eq ((ENNReal.ofReal_lt_ofReal_iff hp').mpr ?_) (ENNReal.ofReal_toReal hm)
    exact div_lt_self hp' (by linarith)
  obtain ⟨T,hT,hST,hpT,hbT⟩ := transfer_lower h hs hH ht hZ hi hl hA hk' φ hS hp hb hb'
  refine ⟨T,hT,hST,hpT,?_⟩
  intro η hη
  have hm' : M = ENNReal.ofReal (1+δ) * ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 1+δ)]
    unfold b
    rw [mul_div_cancel₀ _ (by positivity : 1+δ ≠ 0),ENNReal.ofReal_toReal hm]
  exact hm'.trans_le (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hbT η hη)) bot_le)

end Dar.Boundary.Smoothing
