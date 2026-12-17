module

public import Dar.BoundaryLift

@[expose] public section

/-!
# Boundary variations depending on position and direction

For positive time, move every supporting plane inward at a speed
depending on the point under consideration. Convexity in that point
makes every constraint convex. A uniform contraction of the original
body satisfies all constraints simultaneously.
-/

open MeasureTheory Metric Set Convex ConvexBody Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Dar.Boundary
open Competitor

variable {n : ℕ} {K : ConvexBody (E n)} {F : U n × E n → ℝ} {t : ℝ}

/-- A test of the normal and the position, convex in the position. -/
structure Test (F : U n × E n → ℝ) : Prop where
  cont : Continuous F
  nonneg : ∀ z, 0 ≤ F z
  convex : ∀ u : U n, ConvexOn ℝ univ (fun x : E n => F (u,x))

def varySet (K : ConvexBody (E n)) (F : U n × E n → ℝ) (t : ℝ) : Set (E n) :=
  {x | ∀ u : U n, ⟪x,u.val⟫ + t * F (u,x) ≤ K.innerSupportFun u.val}

/-- Only small nonnegative times are used. Outside the domain where
the constraints define a convex body, we retain the original body. -/
noncomputable def vary (K : ConvexBody (E n)) (F : U n × E n → ℝ) (t : ℝ) :
    ConvexBody (E n) := by
  classical
  exact if h : Convex ℝ (varySet K F t) ∧ IsCompact (varySet K F t) ∧
      (varySet K F t).Nonempty then ⟨_,h.1,h.2.1,h.2.2⟩ else K

private theorem varySet_zero (K : ConvexBody (E n)) (F : U n × E n → ℝ) :
    varySet K F 0 = (K : Set (E n)) := by
  ext x
  rw [← wulffShape_innerSupportFun_eq K, mem_wulffShape_iff]
  simp only [varySet,mem_ofPred_eq,zero_mul,add_zero]

@[simp] theorem vary_zero (K : ConvexBody (E n)) (F : U n × E n → ℝ) :
    vary K F 0 = K := by
  unfold vary
  split
  · exact SetLike.coe_injective (varySet_zero K F)
  · rfl

theorem varySet_subset (K : ConvexBody (E n)) (hF : Test F) (ht : 0 ≤ t) :
    varySet K F t ⊆ (K : Set (E n)) := by
  intro x hx
  rw [← wulffShape_innerSupportFun_eq K, mem_wulffShape_iff]
  exact fun u => (le_add_of_nonneg_right (mul_nonneg ht (hF.nonneg _))).trans (hx u)

theorem vary_subset (K : ConvexBody (E n)) (hF : Test F) (ht : 0 ≤ t) :
    (vary K F t : Set (E n)) ⊆ K := by
  unfold vary
  split
  · exact varySet_subset K hF ht
  · exact Subset.rfl

private theorem compact_varySet (K : ConvexBody (E n)) (hF : Test F) (ht : 0 ≤ t) :
    IsCompact (varySet K F t) := by
  refine K.isCompact.of_isClosed_subset ?_ (varySet_subset K hF ht)
  rw [varySet, ofPred_forall]
  apply isClosed_iInter
  intro u
  exact isClosed_le ((continuous_id.inner continuous_const).add
    (continuous_const.mul (hF.cont.comp (continuous_const.prodMk continuous_id)))) continuous_const

private theorem convex_varySet (K : ConvexBody (E n)) (hF : Test F) (ht : 0 ≤ t) :
    Convex ℝ (varySet K F t) := by
  intro x hx y hy a b ha hb hab u
  have h := (hF.convex u).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left (hx u) ha, mul_le_mul_of_nonneg_left (hy u) hb,
    mul_le_mul_of_nonneg_left h ht, congrArg (fun s => s * K.innerSupportFun u.val) hab]

private theorem relative_bound (hK : (0 : E n) ∈ interior (K : Set (E n))) (hF : Test F) :
    ∃ A : ℝ, 0 < A ∧ ∀ (u : U n) (x : E n), x ∈ K → F (u,x) ≤ A * K.innerSupportFun u.val := by
  obtain ⟨δ,hδ,h⟩ := isCompact_univ.exists_forall_le'
    (continuous_innerSupportFun_sphere K).continuousOn (fun u _ => Rolling.support_pos hK u)
  obtain ⟨M,hM⟩ := ((isCompact_univ (X := U n)).prod K.isCompact).exists_bound_of_continuousOn
    hF.cont.continuousOn
  refine ⟨(|M|+1)/δ,by positivity,fun u x hx => ?_⟩
  calc
    F (u,x) ≤ ‖F (u,x)‖ := le_abs_self _
    _ ≤ M := hM (u,x) ⟨mem_univ _,hx⟩
    _ ≤ |M|+1 := by linarith [le_abs_self M]
    _ = (|M|+1)/δ * δ := (div_mul_cancel₀ _ hδ.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (h u (mem_univ _)) (by positivity)

/-- The defining inequalities hold for all sufficiently small positive
times, and an explicit contraction remains inside. -/
theorem eventually_vary (hK : (0 : E n) ∈ interior (K : Set (E n))) (hF : Test F) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t in 𝓝[≥] (0 : ℝ), 0 < 1 - t*A ∧
      (vary K F t : Set (E n)) = varySet K F t ∧
      (1 - t*A) • (K : Set (E n)) ⊆ (vary K F t : Set (E n)) ∧
      (0 : E n) ∈ interior (vary K F t : Set (E n)) := by
  obtain ⟨A,hA,h⟩ := relative_bound hK hF
  refine ⟨A,hA,?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 / A by positivity))]
    with t ht ht'
  change 0 ≤ t at ht
  have hp : 0 < 1 - t*A := sub_pos.mpr ((lt_div_iff₀ hA).mp ht')
  have hs : (1 - t*A) • (K : Set (E n)) ⊆ varySet K F t := by
    rintro _ ⟨x,hx,rfl⟩ u
    have hm := K.convex.smul_mem_of_zero_mem (interior_subset hK) hx
      (show 1 - t*A ∈ Icc (0:ℝ) 1 from ⟨hp.le, sub_le_self _ (by positivity)⟩)
    rw [real_inner_smul_left]
    linarith only [mul_le_mul_of_nonneg_left (K.inner_le_innerSupportFun u.val hx) hp.le,
      mul_le_mul_of_nonneg_left (h u _ hm) ht]
  have hi : (0 : E n) ∈ interior (varySet K F t) := by
    apply interior_mono hs
    rw [interior_smul₀ hp.ne']
    exact ⟨0,hK,smul_zero _⟩
  have he : (vary K F t : Set (E n)) = varySet K F t := by
    unfold vary
    rw [dite_eq_left ⟨convex_varySet K hF ht,compact_varySet K hF ht,0,interior_subset hi⟩]
    rfl
  rw [he]
  exact ⟨hp,rfl,hs,hi⟩

theorem tendsto_vary (hK : (0 : E n) ∈ interior (K : Set (E n))) (hF : Test F) :
    Tendsto (vary K F) (𝓝[≥] 0) (𝓝 K) := by
  obtain ⟨A,hA,h⟩ := eventually_vary hK hF
  obtain ⟨M,hM⟩ := K.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  have h0 : Tendsto (fun t : ℝ => t*A*|M|) (𝓝[≥] 0) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id (x := 𝓝 (0 : ℝ))) (s := Ici 0)).mul_const A).mul_const |M|
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,h,h0.eventually (gt_mem_nhds hε)] with t ht hv he
  change 0 ≤ t at ht
  refine lt_of_le_of_lt ?_ he
  apply hausdorffDist_le_of_mem_dist (show 0 ≤ t*A*|M| by positivity)
  · intro x hx
    exact ⟨x,vary_subset K hF ht hx,by rw [dist_self]; positivity⟩
  · intro x hx
    refine ⟨(1-t*A) • x,hv.2.2.1 (smul_mem_smul_set hx),?_⟩
    rw [dist_eq_norm,sub_smul,one_smul,sub_sub_cancel,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((hM x hx).trans (le_abs_self M)) (by positivity)

end Dar.Boundary
