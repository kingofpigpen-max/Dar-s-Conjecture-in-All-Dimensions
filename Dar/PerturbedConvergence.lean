module

public import Dar.PerturbedLimit

@[expose] public section

/-!
# Convergence up to independent translations

A failure of uniform convergence would give a sequence of exceptions,
contrary to the compactness statement in maximum position. Choosing
translations within a vanishing error of the infimum of the distances
then gives convergence along any prescribed sequence.
-/

open MeasureTheory Set Filter Topology ConvexBody
open scoped Pointwise

namespace Dar.Perturbed
open Competitor

variable {n : ℕ} {K₀ L₀ : ConvexBody (E n)} {w : ℝ}
variable {K L : ℕ → ConvexBody (E n)} {ε : ℕ → ℝ}

/-- Every minimizer for sufficiently small positive parameter is, after
separate translations, in the prescribed neighborhood of the reference pair. -/
theorem uniform_convergence (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (h₀ : Minimizer w 0 K₀ L₀ K₀ L₀) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioo (0 : ℝ) δ, ∀ K L : ConvexBody (E n),
      Minimizer w ε K₀ L₀ K L →
        ∃ x y : E n, dist (x +ᵥ K,y +ᵥ L) (K₀,L₀) < η := by
  by_contra! hh
  choose ε he X Y hm hb using fun i : ℕ => hh (1 / ((i:ℝ)+1)) (by positivity)
  have ht : Tendsto ε atTop (𝓝 0) := squeeze_zero (fun i => (he i).1.le)
    (fun i => (he i).2.le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ,a,z,_,_,hx,hy⟩ := common_subseq hn hw hw' h₀ (fun i => (he i).1) ht hm
  have hz := WidthFrame.translate_tendsto hy (-z)
  simp only [vadd_vadd,neg_add_cancel,zero_vadd] at hz
  obtain ⟨i,hi⟩ := ((hx.prodMk_nhds hz).eventually (Metric.ball_mem_nhds _ hη)).exists
  exact (hb (φ i) (a i) (-z + a i)).not_gt hi

private theorem near_best (K₀ L₀ K L : ConvexBody (E n)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x y : E n, ∀ a b : E n,
      dist (x +ᵥ K,y +ᵥ L) (K₀,L₀) < dist (a +ᵥ K,b +ᵥ L) (K₀,L₀) + δ := by
  let f (p : E n × E n) := dist (p.1 +ᵥ K,p.2 +ᵥ L) (K₀,L₀)
  have hbd : BddBelow (range f) := ⟨0,by rintro _ ⟨p,rfl⟩; exact dist_nonneg⟩
  obtain ⟨_,⟨p,rfl⟩,hp⟩ := exists_lt_of_csInf_lt (range_nonempty f)
    (lt_add_of_pos_right (sInf (range f)) hδ)
  exact ⟨p.1,p.2,fun a b => hp.trans_le
    (add_le_add_left (csInf_le hbd (mem_range_self (a,b))) δ)⟩

/-- Full-sequence convergence in Hausdorff distance after separate translations. -/
theorem converge (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (h₀ : Minimizer w 0 K₀ L₀ K₀ L₀) (hp : ∀ i, 0 < ε i)
    (hlim : Tendsto ε atTop (𝓝 0)) (hmin : ∀ i, Minimizer w (ε i) K₀ L₀ (K i) (L i)) :
    ∃ x y : ℕ → E n, Tendsto (fun i => x i +ᵥ K i) atTop (𝓝 K₀) ∧
      Tendsto (fun i => y i +ᵥ L i) atTop (𝓝 L₀) := by
  choose x y h using fun i =>
    near_best K₀ L₀ (K i) (L i) (by positivity : 0 < 1 / ((i:ℝ)+1))
  have ht : Tendsto (fun i => (x i +ᵥ K i,y i +ᵥ L i)) atTop (𝓝 (K₀,L₀)) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    obtain ⟨δ,hδ,hh⟩ := uniform_convergence hn hw hw' h₀ (half_pos hη)
    filter_upwards [hlim.eventually (gt_mem_nhds hδ),
        tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hη))] with i hi hi'
    obtain ⟨a,b,hab⟩ := hh _ ⟨hp i,hi⟩ _ _ (hmin i)
    exact (h i a b).trans ((add_lt_add hab hi').trans_eq (add_halves η))
  exact ⟨x,y,ht.fst_nhds,ht.snd_nhds⟩

end Dar.Perturbed
