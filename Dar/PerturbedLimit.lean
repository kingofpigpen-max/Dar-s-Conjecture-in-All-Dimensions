module

public import Dar.PerturbedRate
public import Dar.MaximumSet

@[expose] public section

/-!
# Limits in maximum position

At a cluster point the penalty vanishes. Equality in Minkowski's
inequality gives two translates of common dilates of the reference
bodies. Their maximum overlap fixes the dilation, but it need not
fix the translation of one body relative to the other.
-/

open MeasureTheory Set Filter Topology ConvexBody
open scoped Pointwise

namespace Dar.Perturbed
open Competitor

variable {n : ℕ} {K₀ L₀ X Y : ConvexBody (E n)} {w : ℝ}
variable {K L : ℕ → ConvexBody (E n)} {ε : ℕ → ℝ}

private theorem scale_unique (hn : 0 < n) (h₀ : Normalized K₀ L₀)
    {r : ℝ} (hr : 0 < r) {z : E n} (h : Normalized (r • K₀) (z +ᵥ r • L₀)) : r = 1 := by
  have h₁ := h.maximum (-z)
  rw [coe_vadd,neg_vadd_vadd] at h₁
  have he := overlap_smul hr K₀ L₀ 0
  rw [zero_vadd,smul_zero,zero_vadd,h₀.unit,mul_one] at he
  have h₂ := h.unit
  rw [coe_vadd,overlap_smul hr] at h₂
  have h₃ : 1 ≤ r ^ n := h₂.symm.le.trans
    (mul_le_of_le_one_right (pow_nonneg hr.le _) (h₀.maximum _))
  exact (pow_left_inj₀ hr.le zero_le_one hn.ne').mp
    ((le_antisymm (he.symm.le.trans h₁) h₃).trans (one_pow n).symm)

/-- In maximum position the only ambiguity left by the zero penalty
is a common translation and a maximizing translation of the second body. -/
theorem normalized_rigidity (hn : 2 ≤ n) (h₀ : Normalized K₀ L₀)
    (h : Normalized X Y) (he : J K₀ L₀ X Y = 0) :
    ∃ a z : E n, z ∈ Cut.maxSet K₀ L₀ ∧ a +ᵥ X = K₀ ∧ a +ᵥ Y = z +ᵥ L₀ := by
  obtain ⟨r,hr,x,y,hx,hy⟩ := (J_eq_zero_iff hn h₀.left h₀.right h.left h.right).mp he
  have ht := h.vadd (-x)
  rw [hx,hy,neg_vadd_vadd,vadd_vadd] at ht
  have h1 := scale_unique (by omega) h₀ hr ht
  rw [h1,one_smul,one_smul] at ht
  refine ⟨-x,-x+y,?_,?_,?_⟩
  · rw [Cut.maxSet,mem_ofPred_eq,← coe_vadd]
    exact ht.unit
  · rw [hx,h1,one_smul,neg_vadd_vadd]
  · rw [hy,h1,one_smul,vadd_vadd]

private theorem vanishing (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (h₀ : Minimizer w 0 K₀ L₀ K₀ L₀) (hp : ∀ i, 0 < ε i)
    (hlim : Tendsto ε atTop (𝓝 0)) (hmin : ∀ i, Minimizer w (ε i) K₀ L₀ (K i) (L i)) :
    Tendsto (fun i => J K₀ L₀ (K i) (L i)) atTop (𝓝 0) ∧
      ∃ d : ℝ, ∀ᶠ i in atTop,
        J K₀ L₀ (K i) (L i) + 2 * Real.sqrt (v (K i) * v (L i)) ≤ d := by
  obtain ⟨M,A,_,hA,h⟩ := uniform_bounds hn hw hw' h₀
  have hl : ∀ᶠ i in atTop, ε i ∈ Ioc (0 : ℝ) 1 := by
    filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with i hi
    exact ⟨hp i,hi.le⟩
  constructor
  · have hl' := hlim.const_mul A
    rw [mul_zero] at hl'
    refine squeeze_zero' (Eventually.of_forall fun i =>
      J_nonneg hn h₀.toNormalized.left h₀.toNormalized.right (K i) (L i)) ?_ hl'
    filter_upwards [hl] with i hi
    exact (h _ hi _ _ (hmin i)).2
  refine ⟨A + 2 * Real.sqrt M,?_⟩
  filter_upwards [hl] with i hi
  obtain ⟨hv,hj⟩ := h _ hi _ _ (hmin i)
  exact add_le_add (hj.trans (mul_le_of_le_one_right hA hi.2))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) (by norm_num))

/-- A subsequence in a common frame retains maximum position and
converges to the reference pair up to a maximizing translation. -/
theorem common_subseq (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (h₀ : Minimizer w 0 K₀ L₀ K₀ L₀) (hp : ∀ i, 0 < ε i)
    (hlim : Tendsto ε atTop (𝓝 0)) (hmin : ∀ i, Minimizer w (ε i) K₀ L₀ (K i) (L i)) :
    ∃ (φ : ℕ → ℕ) (x : ℕ → E n) (z : E n), StrictMono φ ∧ z ∈ Cut.maxSet K₀ L₀ ∧
      Tendsto (fun i => x i +ᵥ K (φ i)) atTop (𝓝 K₀) ∧
      Tendsto (fun i => x i +ᵥ L (φ i)) atTop (𝓝 (z +ᵥ L₀)) := by
  obtain ⟨hj,d,hd⟩ := vanishing hn hw hw' h₀ hp hlim hmin
  obtain ⟨S,hS,hs⟩ := common_compact (by omega) h₀.toNormalized.left h₀.toNormalized.right d
  have he : ∀ᶠ i in atTop, ∃ x : E n, (x +ᵥ K i,x +ᵥ L i) ∈ S := by
    filter_upwards [hd] with i hi
    exact hs _ _ (hmin i).toNormalized hi
  obtain ⟨s,x,hx⟩ := eventually_iff_exists_mem.mp he
  choose! a ha using hx
  let F (i : ℕ) := (a i +ᵥ K i,a i +ᵥ L i)
  have hf : ∀ᶠ i in atTop, F i ∈ S := by filter_upwards [x] with i hi using ha i hi
  obtain ⟨⟨X,Y⟩,_,φ,hφ,ht⟩ := hS.tendsto_subseq' hf.frequently
  have hXY : Normalized X Y :=
    closed_normalized.mem_of_tendsto ht (Eventually.of_forall fun i =>
      (hmin (φ i)).toNormalized.vadd (a (φ i)))
  have hzero : J K₀ L₀ X Y = 0 := by
    refine tendsto_nhds_unique (((continuous_J K₀ L₀).tendsto (X,Y)).comp ht) ?_
    exact (hj.comp hφ.tendsto_atTop).congr fun i =>
      (J_vadd (a (φ i)) (a (φ i)) K₀ L₀ _ _).symm
  obtain ⟨b,z,hz,hb,hb'⟩ := normalized_rigidity hn h₀.toNormalized hXY hzero
  refine ⟨φ,fun i => b + a (φ i),z,hφ,hz,?_,?_⟩
  · rw [← hb]
    exact (WidthFrame.translate_tendsto ht.fst_nhds b).congr fun i => vadd_vadd _ _ _
  · rw [← hb']
    exact (WidthFrame.translate_tendsto ht.snd_nhds b).congr fun i => vadd_vadd _ _ _

end Dar.Perturbed
