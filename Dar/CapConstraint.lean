module

public import Dar.CapPerturb
public import Dar.CapCompact
public import Dar.OverlapVariation

@[expose] public section

/-!
# A cylinder constraint on the limiting minimum

Pass the upper bound for every fixed perturbation and translation to
the limit. At the limiting pair the variational inequality identifies
a finite cylinder bound. This only uses ordinary Hausdorff convergence
of the two summands and convergence of the inverse maps after projection.
-/

open MeasureTheory Set Filter Topology ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Cut
open Competitor Selection WidthFrame

variable {n : ℕ} {K L C X Y Z H : ConvexBody (E n)} {P Q : Bodies n} {w : ℝ}
variable {μ ν σ τ : Measure (U n)} {u : ℕ → U n} {p : ℕ → Ioo (0 : ℝ) 1}
variable {pos : Position P K L C} {S : Submodule ℝ (E n)} {ε : ℕ → ℝ} {D : ℝ}
variable {e : ℕ → E n ≃L[ℝ] E n} {a : ℕ → E n} {J : E n →L[ℝ] E n}

private theorem eventually_three {F : ℕ → E n →L[ℝ] E n}
    (hJ : Tendsto F atTop (𝓝 J)) (hH : ∀ x ∈ H, ‖J x‖ ≤ 2) :
    ∀ᶠ i in atTop, ∀ x ∈ H, ‖F i x‖ ≤ 3 := by
  obtain ⟨R,hR,hxR⟩ := H.isCompact.isBounded.exists_pos_norm_le
  have ht : Tendsto (fun i => ‖F i - J‖ * R) atTop (𝓝 0) := by
    simpa using (hJ.sub (tendsto_const_nhds (x := J))).norm.mul_const R
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with i hi
  intro x hx
  have h : ‖(F i - J) x‖ ≤ 1 := ((F i - J).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (hxR x hx) (norm_nonneg _)).trans hi.le)
  have h' := (norm_add_le (J x) ((F i - J) x)).trans (add_le_add (hH x hx) h)
  rw [sub_apply,add_sub_cancel] at h'
  exact h'.trans_eq (by norm_num)

/-- The limiting first measure is carried by the orthogonal complement
of the kernel of the limiting projected inverse. -/
theorem limit_constraint (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w n P) (hc : Contacts K L C μ ν)
    (hs : ∀ v ∈ μ.support, v.val ∈ S)
    (A : ∀ i, CutPiece pos (u i) (p i)) (B : ∀ i, CutPiece pos (-(u i)) (other (p i)))
    (hε : ∀ i, 0 ≤ ε i) (h0 : Tendsto ε atTop (𝓝 0))
    (he : ∀ i, SmallError μ (A i) (B i) (ε i))
    (hD : 0 ≤ D) (hq : ∀ i, mass μ (A i) ≤ D*(p i).val)
    (hv : ∀ i, ∀ V : Set (E n), volume.real (e i '' V) = volume.real V / (p i).val)
    (hX : Tendsto (fun i => frame (e i) (a i) (A i).X) atTop (𝓝 X))
    (hY : Tendsto (fun i => frame (e i) (a i) ((A i).z +ᵥ (A i).Y)) atTop (𝓝 Y))
    (hlim : Tendsto (fun i => capSupport μ ν (A i) / (p i).val) atTop (𝓝 1))
    (hJ : Tendsto (fun i => S.starProjection.comp (e i).symm.toContinuousLinearMap) atTop (𝓝 J))
    (hm : (model.data w).Minimizer w n Q) (hq' : Position Q X Y Z)
    (hσ : Contacts X Y Z σ τ) : Feasible J σ (6*D/(n:ℝ)) := by
  have hn' : 0 < n := by omega
  suffices h : ∀ R : ConvexBody (E n), (0 : E n) ∈ R → (∀ x ∈ R, ‖J x‖ ≤ 2) →
      Dual.pair σ R ≤ 6*D/(n:ℝ) by
    have := hσ.finite
    intro R hR
    obtain ⟨x,hx⟩ := R.nonempty
    rw [← pair_vadd hσ.symm.balance (-x)]
    refine h _ ?_ ?_
    · rw [← SetLike.mem_coe,coe_vadd]
      exact ⟨x,hx,neg_add_cancel _⟩
    intro y hy
    rw [← SetLike.mem_coe,coe_vadd] at hy
    obtain ⟨v,hv',rfl⟩ := hy
    change ‖J (-x+v)‖ ≤ 2
    rw [map_add,map_neg]
    exact (norm_add_le _ _).trans (by rw [norm_neg]; linarith only [hR x hx,hR v hv'])
  intro R hR hR'
  apply (mul_le_mul_iff_right₀ (by linarith : 0 < 2*w-1)).mp
  rw [← (hq'.cost_eq hn' hw hw' hm hσ R).1]
  refine hq'.overlap_variation hn hw hw' hm hR (by positivity) ?_
  intro t ht z
  have hh := hlim.add ((h0.add_const (2*(t*3)*D)).div_const (n:ℝ))
  rw [zero_add,show 2*(t*3)*D / (n:ℝ) = t*(6*D/(n:ℝ)) by ring] at hh
  refine le_of_tendsto_of_tendsto
    (tendsto_inter_volume (hX.add (tendsto_const_nhds (x := t • R))) (translate_tendsto hY z))
    (hh.pow n) ?_
  filter_upwards [eventually_three hJ hR'] with i hi
  exact frame_perturb hn hw hw' hp hc hs (A i) (B i) (hε i) (he i) hD (hq i)
    (e i) (a i) z (hv i) (by norm_num : (0:ℝ) ≤ 3) hi ht

end Dar.Cut
