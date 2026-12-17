module

public import Dar.Alternative
public import PaperLib.Geometry.Convex.ConvexJoin
public import PaperLib.Geometry.Convex.MixedVolume.CauchyProjection

@[expose] public section

/-!
# A variational bound for the second factor in the selection argument

All convex bodies in the inverse image of the closed unit ball are
admissible tests. A convex hull combines two tests without leaving this
set. This gives additivity of the optimal upper bound under splitting
the measure. The bound is finite precisely when the measure is carried
by the orthogonal complement of the kernel.
-/

open MeasureTheory Set Metric ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Selection

open Competitor Dar.Dual

variable {n r : ℕ} {T : E n →L[ℝ] E r} {μ μ₁ μ₂ : Measure (U n)} {c d t : ℝ}

/-- An upper bound for the support pairing on the closed cylinder of T.
No balance or nondegeneracy hypothesis is needed for this definition. -/
def Feasible (T : E n →L[ℝ] E r) (μ : Measure (U n)) (c : ℝ) : Prop :=
  ∀ X : ConvexBody (E n), (∀ x ∈ X, ‖T x‖ ≤ 1) → pair μ X ≤ c

private theorem zero_admissible (T : E n →L[ℝ] E r) :
    ∀ x ∈ (0 : ConvexBody (E n)), ‖T x‖ ≤ 1 := by
  rintro x hx
  obtain rfl : x = 0 := hx
  simp

private theorem zero_pair (μ : Measure (U n)) : pair μ 0 = 0 := by
  have hz : h (0 : ConvexBody (E n)) = 0 := by
    funext u
    obtain ⟨x,hx,he⟩ := (0 : ConvexBody (E n)).exists_mem_inner_eq_innerSupportFun u.val
    obtain rfl : x = 0 := hx
    exact he.symm.trans (inner_zero_left _)
  simp [pair,hz]

theorem Feasible.nonneg (hf : Feasible T μ c) : 0 ≤ c :=
  (zero_pair μ).symm.le.trans (hf 0 (zero_admissible T))

theorem Feasible.mono (hf : Feasible T μ c) (hcd : c ≤ d) : Feasible T μ d :=
  fun X hx => (hf X hx).trans hcd

private theorem integrable_h (μ : Measure (U n)) [IsFiniteMeasure μ] (X : ConvexBody (E n)) :
    Integrable (h X) μ :=
  (Convex.continuous_innerSupportFun_sphere X).integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact

private theorem pair_le (μ : Measure (U n)) [IsFiniteMeasure μ] {X Y : ConvexBody (E n)}
    (hxy : X ≤ Y) : pair μ X ≤ pair μ Y := by
  refine mul_le_mul_of_nonneg_left (integral_mono (integrable_h _ _) (integrable_h _ _) ?_)
    (by positivity)
  exact fun _ => innerSupportFun_le_iff.mpr fun _ hx => Y.inner_le_innerSupportFun _ (hxy hx)

private theorem join_admissible {X Y : ConvexBody (E n)} (hx : ∀ x ∈ X, ‖T x‖ ≤ 1)
    (hy : ∀ y ∈ Y, ‖T y‖ ≤ 1) : ∀ z ∈ X.convexJoin Y, ‖T z‖ ≤ 1 := by
  have hc : Convex ℝ {z | ‖T z‖ ≤ 1} := by
    simp_rw [← mem_closedBall_zero_iff]
    exact (convex_closedBall (0 : E r) 1).linear_preimage T.toLinearMap
  exact fun _ hz => convexHull_min (union_subset (fun _ h => hx _ h)
    (fun _ h => hy _ h)) hc (mem_convexJoin.mp hz)

/-- Split any bound exactly, including the slack. Taking the supremum
on the first family leaves the rest available for every second test. -/
theorem Feasible.split [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hf : Feasible T μ c) (he : μ₁ + μ₂ = μ) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₁ + c₂ = c ∧
      Feasible T μ₁ c₁ ∧ Feasible T μ₂ c₂ := by
  let S := {a : ℝ | ∃ X : ConvexBody (E n), (∀ x ∈ X, ‖T x‖ ≤ 1) ∧ pair μ₁ X = a}
  have hs : S.Nonempty := ⟨0,0,zero_admissible T,zero_pair _⟩
  have hu (Y : ConvexBody (E n)) (hy : ∀ y ∈ Y, ‖T y‖ ≤ 1) : c - pair μ₂ Y ∈ upperBounds S := by
    rintro _ ⟨X,hx,rfl⟩
    have h := hf (X.convexJoin Y) (join_admissible hx hy)
    rw [← he,pair_add] at h
    exact le_sub_iff_add_le.mpr
      ((add_le_add (pair_le μ₁ (X.le_convexJoin_left Y))
        (pair_le μ₂ (X.le_convexJoin_right Y))).trans h)
  have h₁ : Feasible T μ₁ (sSup S) := fun X hx =>
    le_csSup (show BddAbove S from ⟨_,hu 0 (zero_admissible T)⟩) ⟨X,hx,rfl⟩
  have h₂ : Feasible T μ₂ (c - sSup S) := by
    intro Y hy
    exact le_sub_comm.mp (csSup_le hs (hu Y hy))
  exact ⟨_,_,h₁.nonneg,h₂.nonneg,add_sub_cancel _ _,h₁,h₂⟩

private theorem pair_scale (ht : 0 < t) (μ : Measure (U n)) (X : ConvexBody (E n)) :
    pair μ (t • X) = t * pair μ X := by
  have he : h (t • X) = fun u => t * h X u := funext fun _ => innerSupportFun_smul ht.le _ _
  unfold pair
  rw [he, integral_const_mul, mul_left_comm]

/-- Scaling the map scales the cost by the reciprocal factor. -/
theorem Feasible.smul (hf : Feasible T μ c) (ht : 0 < t) :
    Feasible (t • T) μ (c / t) := by
  intro X hx
  have hs : ∀ y ∈ t • X, ‖T y‖ ≤ 1 := by
    intro y hy
    rw [← SetLike.mem_coe,coe_smul] at hy
    obtain ⟨x,hx',rfl⟩ := hy
    rw [map_smul]
    exact hx x hx'
  have h := hf _ hs
  rw [pair_scale ht,mul_comm] at h
  exact (le_div_iff₀ ht).mpr h

theorem feasible_smul_iff (ht : 0 < t) :
    Feasible (t • T) μ (c / t) ↔ Feasible T μ c := by
  refine ⟨fun hf => ?_,fun hf => hf.smul ht⟩
  have h := hf.smul (inv_pos.mpr ht)
  rwa [inv_smul_smul₀ ht.ne', div_inv_eq_mul, div_mul_cancel₀ _ ht.ne'] at h

private theorem orthogonal_of_pair_le_zero [IsFiniteMeasure μ] {v : E n}
    (hp : pair μ (symmSegment v) ≤ 0) (u : U n) (hu : u ∈ μ.support) :
    ⟪v,u.val⟫ = 0 := by
  have hn : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    subst n
    have hnorm := mem_sphere_zero_iff_norm.mp u.property
    simp [Subsingleton.elim u.val 0] at hnorm
  have hcont : Continuous (fun w : U n => |⟪v,w.val⟫|) :=
    (continuous_const.inner continuous_subtype_val).abs
  have hi : Integrable (fun w : U n => |⟪v,w.val⟫|) μ :=
    hcont.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  simp only [pair,h,innerSupportFun_symmSegment] at hp
  have hz : (∫ w : U n, |⟪v,w.val⟫| ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ => abs_nonneg _)
    by_contra! hpos
    exact hp.not_gt (mul_pos (by positivity) hpos)
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hi).mp hz
  exact abs_eq_zero.mp (Measure.support_subset_of_isClosed
    (isClosed_eq hcont continuous_const) hae hu)

/-- Arbitrarily long symmetric segments in a kernel direction are
admissible. Their pairing must vanish. -/
theorem Feasible.support [IsFiniteMeasure μ] (hf : Feasible T μ c) :
    ∀ u ∈ μ.support, u.val ∈ (LinearMap.ker T.toLinearMap)ᗮ := by
  intro u hu
  apply (Submodule.mem_orthogonal _ _).mpr
  intro v hv
  change T v = 0 at hv
  refine orthogonal_of_pair_le_zero ?_ u hu
  by_contra! hpos
  let a := (c + 1) / pair μ (symmSegment v)
  have ha : 0 < a := div_pos (add_pos_of_nonneg_of_pos hf.nonneg zero_lt_one) hpos
  have had : ∀ y ∈ a • symmSegment v, ‖T y‖ ≤ 1 := by
    intro y hy
    rw [← SetLike.mem_coe,coe_smul,coe_symmSegment] at hy
    obtain ⟨_,⟨s,_,rfl⟩,rfl⟩ := hy
    simp [hv]
  have hle := hf _ had
  rw [pair_scale ha,show a * pair μ (symmSegment v) = c+1 from div_mul_cancel₀ _ hpos.ne'] at hle
  linarith

/-- A nonzero measure has a strictly positive cost for every feasible map. -/
theorem Feasible.pos [IsFiniteMeasure μ] (hf : Feasible T μ c) (hm : μ ≠ 0) : 0 < c := by
  obtain ⟨u,hu⟩ := Measure.nonempty_support hm
  by_contra! hc
  let a := (‖T u.val‖ + 1)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have ht : ∀ x ∈ symmSegment u.val, ‖(a • T) x‖ ≤ 1 := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_symmSegment.mp hx
    rw [smul_apply,map_smul,norm_smul,norm_smul,
      Real.norm_of_nonneg ha.le,Real.norm_eq_abs]
    apply (inv_mul_le_iff₀ (by positivity : 0 < ‖T u.val‖ + 1)).mpr
    rw [mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr hs)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hz := orthogonal_of_pair_le_zero
    (((hf.smul ha) _ ht).trans (div_nonpos_of_nonpos_of_nonneg hc ha.le)) u hu
  rw [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp u.property,one_pow] at hz
  exact one_ne_zero hz

/-- A right inverse on the range gives bounded representatives modulo
the kernel. Support directions orthogonal to the kernel see the same
linear functional on each representative. -/
theorem exists_feasible [IsFiniteMeasure μ]
    (hs : ∀ u ∈ μ.support, u.val ∈ (LinearMap.ker T.toLinearMap)ᗮ) :
    ∃ c : ℝ, Feasible T μ c := by
  let f := T.toLinearMap
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let S := g.toContinuousLinearMap
  have hS (x : E n) : x - S (f.rangeRestrict x) ∈ LinearMap.ker T.toLinearMap := by
    have he : f.rangeRestrict (g (f.rangeRestrict x)) = f.rangeRestrict x :=
      LinearMap.congr_fun hg _
    change f (x - g (f.rangeRestrict x)) = 0
    rw [map_sub,sub_eq_zero]
    exact congrArg Subtype.val he.symm
  refine ⟨(n : ℝ)⁻¹ * ∫ _ : U n, ‖S‖ ∂μ,?_⟩
  intro X hx
  refine mul_le_mul_of_nonneg_left
    (integral_mono_ae (integrable_h μ X) (integrable_const _) ?_) (by positivity)
  filter_upwards [Measure.support_mem_ae (μ := μ)] with u hu
  apply innerSupportFun_le_iff.mpr
  intro x hx'
  have he := (Submodule.mem_orthogonal _ _).mp (hs u hu) _ (hS x)
  rw [inner_sub_left,sub_eq_zero] at he
  rw [he]
  have hb : ‖S (f.rangeRestrict x)‖ ≤ ‖S‖ := (S.le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg S) (hx x hx'))
  exact (real_inner_le_norm _ _).trans (by
    rw [mem_sphere_zero_iff_norm.mp u.property,mul_one]
    exact hb)

theorem exists_feasible_iff [IsFiniteMeasure μ] :
    (∃ c : ℝ, Feasible T μ c) ↔
      ∀ u ∈ μ.support, u.val ∈ (LinearMap.ker T.toLinearMap)ᗮ :=
  ⟨fun ⟨_,hf⟩ => hf.support, exists_feasible⟩

end Dar.Selection
