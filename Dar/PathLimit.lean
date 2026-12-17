module

public import Dar.PathData

@[expose] public section

/-!
# Compact control of data in the homotopy

Uniform convergence controls the image of the entire family of
segments. Uniform Lipschitz constants bound both derivatives.
No continuity of the limiting derivatives is required.
-/

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff NNReal

namespace Dar.Gibbs.Path
open Competitor

noncomputable section

variable {n k : ℕ} {Γ Q : E n → E n} {J U : Set (E n)}
  {γ q : ℕ → E n → E n} {K M : ℝ≥0}

abbrev interval := Icc (0:ℝ) 1

structure Limit (J U : Set (E n)) (Γ Q : E n → E n) (γ q : ℕ → E n → E n)
    (K M : ℝ≥0) : Prop where
  compact : IsCompact J
  openSet : IsOpen U
  outer : LipschitzWith K Γ
  inner : LipschitzWith M Q
  image : ∀ s ∈ interval, ∀ y ∈ J, Γ (linearPath Q s y) ∈ U
  lipΓ : ∀ i, LipschitzWith K (γ i)
  lipQ : ∀ i, LipschitzWith M (q i)
  convΓ : TendstoUniformly γ Γ atTop
  convQ : TendstoUniformly q Q atTop

namespace Limit
variable (H : Limit J U Γ Q γ q K M)
include H

theorem moving_tendsto (s : ℝ) (y : E n) :
    Tendsto (fun i => linearPath (q i) s y) atTop (𝓝 (linearPath Q s y)) :=
  tendsto_const_nhds.add ((H.convQ.tendsto_at y).const_smul s)

theorem compact_image :
    ∃ B : Set (E n), IsCompact B ∧ B ⊆ U ∧
      ∀ᶠ i in atTop, ∀ s ∈ interval, ∀ y ∈ J, γ i (linearPath (q i) s y) ∈ B := by
  let f := fun p : ℝ × E n => Γ (linearPath Q p.1 p.2)
  have hf : Continuous f := H.outer.continuous.comp (path_continuous H.inner.continuous)
  have hc := (isCompact_Icc.prod H.compact).image (s:=interval ×ˢ J) hf
  have hu : f '' (interval ×ˢ J) ⊆ U := by
    rintro _ ⟨⟨s,y⟩,⟨hs,hy⟩,rfl⟩
    exact H.image s hs y hy
  obtain ⟨δ,hδ,hb⟩ := hc.exists_cthickening_subset_open H.openSet hu
  refine ⟨_,hc.cthickening,hb,?_⟩
  let ε := δ/((K:ℝ)+1)
  have hε : 0 < ε := by unfold ε; positivity
  filter_upwards [Metric.tendstoUniformly_iff.mp H.convΓ ε hε,
    Metric.tendstoUniformly_iff.mp H.convQ ε hε] with i h₁ h₂
  intro s hs y hy
  apply thickening_subset_cthickening
  refine Metric.mem_thickening_iff.mpr ⟨_,⟨(s,y),⟨hs,hy⟩,rfl⟩,?_⟩
  rw [dist_comm]
  have he : dist (linearPath Q s y) (linearPath (q i) s y) ≤ ε := by
    rw [linearPath,linearPath,dist_add_left,dist_smul₀,Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left dist_nonneg hs.2).trans (h₂ y).le
  refine (dist_triangle _ (Γ (linearPath (q i) s y)) _).trans_lt ?_
  have hm := (H.outer.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left he (by positivity))
  refine (add_lt_add_of_le_of_lt hm (h₁ _)).trans_eq ?_
  rw [← add_one_mul,mul_div_cancel₀ _ (by positivity : (K:ℝ)+1 ≠ 0)]

theorem in_domain :
    ∀ᶠ i in atTop, ∀ s ∈ interval, ∀ y ∈ J, γ i (linearPath (q i) s y) ∈ U := by
  obtain ⟨_,_,hu,h⟩ := H.compact_image
  exact h.mono fun _ hi s hs y hy => hu (hi s hs y hy)

theorem compact_data :
    ∃ L : Set (Data n), IsCompact L ∧ (∀ p ∈ L, p.2.2.1 ∈ U) ∧
      ∀ᶠ i in atTop, MapsTo (sample (γ i) (q i)) (interval ×ˢ J) L := by
  obtain ⟨B,hb,hu,h⟩ := H.compact_image
  let D := cthickening 1 (Q '' J)
  have hd : IsCompact D := (H.compact.image H.inner.continuous).cthickening
  have ha := isCompact_closedBall (0 : E n →L[ℝ] E n) (M:ℝ)
  have hc := isCompact_closedBall (0 : E n →L[ℝ] E n) (K:ℝ)
  refine ⟨_,((show IsCompact interval from isCompact_Icc).prod H.compact).prod ((hd.prod ha).prod (hb.prod hc)),
    fun _ hp => hu hp.2.2.1,?_⟩
  filter_upwards [h,Metric.tendstoUniformly_iff.mp H.convQ 1 one_pos] with i hi hq
  rintro ⟨s,y⟩ ⟨hs,hy⟩
  have hq' : q i y ∈ D := thickening_subset_cthickening _ _ (mem_thickening_iff.mpr
    ⟨_,⟨y,hy,rfl⟩,(dist_comm _ _).trans_lt (hq y)⟩)
  refine ⟨⟨hs,hy⟩,⟨hq',?_⟩,hi s hs y hy,?_⟩
  · exact mem_closedBall_zero_iff.mpr (norm_fderiv_le_of_lipschitz ℝ (H.lipQ i))
  · exact mem_closedBall_zero_iff.mpr (norm_fderiv_le_of_lipschitz ℝ (H.lipΓ i))

theorem sample_tendsto {s : ℝ} {y : E n}
    (hdQ : Tendsto (fun i => fderiv ℝ (q i) y) atTop (𝓝 (fderiv ℝ Q y)))
    (hdΓ : Tendsto (fun i => fderiv ℝ (γ i) (linearPath (q i) s y)) atTop
      (𝓝 (fderiv ℝ Γ (linearPath Q s y)))) :
    Tendsto (fun i => sample (γ i) (q i) (s,y)) atTop (𝓝 (sample Γ Q (s,y))) := by
  have h := H.convΓ.tendsto_comp H.outer.continuous.continuousAt (H.moving_tendsto s y)
  exact tendsto_const_nhds.prodMk_nhds (((H.convQ.tendsto_at y).prodMk_nhds hdQ).prodMk_nhds
    (h.prodMk_nhds hdΓ))

end Limit

end
end Dar.Gibbs.Path
