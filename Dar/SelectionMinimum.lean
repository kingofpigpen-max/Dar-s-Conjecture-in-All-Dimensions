module

public import Dar.WidthCompact
public import Dar.WidthChoice

@[expose] public section

/-!
# Attainment of the width minimum

Choose a decreasing sequence of admissible width sums. The third
summand bounds the operator in normalized frames. These changes of
coordinates preserve all three widths as well as the cylinder bound.
-/

open Filter Set Topology
open scoped Pointwise

namespace Dar.Selection
open Competitor

variable {n j r : ℕ} {w : ℝ} {P : Bodies (j+1)}

private theorem tendsto_width {T : E n →L[ℝ] E r} {K : ConvexBody (E n)}
    {τ : ℕ → E n →L[ℝ] E r} {k : ℕ → ConvexBody (E n)}
    (ht : Tendsto τ atTop (𝓝 T)) (hk : Tendsto k atTop (𝓝 K)) :
    Tendsto (fun i => W (τ i) (k i)) atTop (𝓝 (W T K)) :=
  ((continuous_W n r).tendsto _).comp (ht.prodMk_nhds hk)

/-- Among normalized minimizers and admissible maps to the prescribed
contact dimension there is a pair and a map of least total width. -/
theorem exists_selected (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).HighMinimizer w contactRank j P)
    (hr : r = contactRank (j+1) P) :
    ∃ (R : Bodies (j+1)) (K L C : ConvexBody (E (j+1))) (T : E (j+1) →L[ℝ] E r),
      Selected w R K L C T := by
  let S := {s : ℝ | ∃ (R : Bodies (j+1)) (K L C : ConvexBody (E (j+1)))
      (T : E (j+1) →L[ℝ] E r), (model.data w).Minimizer w (j+1) R ∧
        Position R K L C ∧ Admissible w T K L ∧ widthSum T K L C = s}
  have hne : S.Nonempty := by
    obtain ⟨R,K,L,C,T,hm,hpos,ha⟩ := exists_admissible hw hw' hp hr
    exact ⟨_, R,K,L,C,T,hm,hpos,ha,rfl⟩
  have hbd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨R,K,L,C,T,_,_,_,rfl⟩
    exact add_nonneg (add_nonneg (W_nonneg T K) (W_nonneg T L)) (W_nonneg T C)
  obtain ⟨s,hs,hlim,hmem⟩ := exists_seq_tendsto_sInf hne hbd
  unfold S at hmem
  choose R K L C T hm hpos had heq using hmem
  have hb (i : ℕ) : W (T i) (C i) ≤ s 0 :=
    (le_add_of_nonneg_left (add_nonneg (W_nonneg (T i) (K i)) (W_nonneg (T i) (L i)))).trans
      ((heq i).le.trans (hs (Nat.zero_le i)))
  have hn := Nat.succ_pos j
  obtain ⟨φ,e,a,R₀,K₀,L₀,C₀,T₀,hφ,_,hm₀,hpos₀,hK,hL,hC,hT⟩ :=
    widthCompact hn hw hw' T hm hpos hb
  have had₀ := admissible_limit hn w hpos₀.left_nonempty hpos₀.right_nonempty hT hK hL
    (fun i => ((had (φ i)).map hn (e i)).translate hn a a)
  have hsum : Tendsto (s ∘ φ) atTop (𝓝 (widthSum T₀ K₀ L₀ C₀)) := by
    refine (((tendsto_width hT hK).add (tendsto_width hT hL)).add (tendsto_width hT hC)).congr ?_
    intro i
    simp only [Function.comp_apply, W_vadd, WidthFrame.W_pull]
    exact heq (φ i)
  have hsInf := tendsto_nhds_unique hsum (hlim.comp hφ.tendsto_atTop)
  refine ⟨R₀,K₀,L₀,C₀,T₀,hm₀,hpos₀,had₀,?_⟩
  intro Q X Y Z H hq hz hf
  exact hsInf.le.trans (csInf_le hbd ⟨Q,X,Y,Z,H,hq,hz,hf,rfl⟩)

end Dar.Selection
