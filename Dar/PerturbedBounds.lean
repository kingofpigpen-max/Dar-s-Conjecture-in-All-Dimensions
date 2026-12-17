module

public import Dar.PerturbedPenalty

@[expose] public section

/-!
# Bounds for the first mixed volume

For a full-dimensional reference body the cosine transform of the
surface area measure has positive minimum on the sphere. Integrating
the support of the segment joining two points of the test body yields
a uniform bound for their distance.
-/

open MeasureTheory Set Filter Topology ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Perturbed
open Competitor

variable {n : ℕ} {K K₀ L₀ : ConvexBody (E n)}

theorem continuous_v : Continuous (v (n := n)) :=
  continuous_volume_real.rpow_const fun _ => Or.inr (by positivity)

theorem continuous_first (K : ConvexBody (E n)) : Continuous (first K) := by
  unfold first
  simp_rw [mixedQuermassintegral_def]
  apply continuous_mixedVolume.comp
    (f := fun X => fun i : Fin n => if i.val + 0 + 1 < n then K
      else if i.val + 0 + 1 = n then X else unitBall n)
  apply continuous_pi
  intro i
  split_ifs <;> first | exact continuous_id | exact continuous_const

theorem continuous_J (K₀ L₀ : ConvexBody (E n)) :
    Continuous fun p : ConvexBody (E n) × ConvexBody (E n) => J K₀ L₀ p.1 p.2 :=
  ((continuous_const.mul (((continuous_first K₀).comp continuous_fst).div_const _)).add
    (continuous_const.mul (((continuous_first L₀).comp continuous_snd).div_const _))).sub
      (continuous_const.mul (((continuous_v.comp continuous_fst).mul
        (continuous_v.comp continuous_snd)).sqrt))

theorem continuous_width : Continuous (width (n := n)) :=
  (continuous_first _).div_const _

theorem continuous_Z :
    Continuous fun p : ℝ × ConvexBody (E n) => Z p.1 p.2 :=
  continuous_snd.add (((continuous_fst.pow 2).mul
    (continuous_width.comp continuous_snd)).smul continuous_const)

theorem continuous_T {w : ℝ} (hw : 0 ≤ w) (K₀ L₀ : ConvexBody (E n)) :
    Continuous fun p : ConvexBody (E n) × ConvexBody (E n) × ℝ =>
      T w p.2.2 K₀ L₀ p.1 p.2.1 1 := by
  have h₁ := (continuous_v (n := n)).comp
    (continuous_fst (X := ConvexBody (E n)) (Y := ConvexBody (E n) × ℝ))
  have h₂ := (continuous_v (n := n)).comp
    (continuous_fst.comp (continuous_snd (X := ConvexBody (E n)) (Y := ConvexBody (E n) × ℝ)))
  exact (((h₁.mul h₂).rpow_const fun _ => Or.inr hw).mul continuous_const).sub
    ((continuous_snd.comp continuous_snd).mul ((continuous_J K₀ L₀).comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))

private theorem cosine_lower (hn : 0 < n) (hK : (interior (K : Set (E n))).Nonempty) :
    ∃ b : ℝ, 0 < b ∧ ∀ v : U n,
      b ≤ ∫ u : U n, |⟪u.val,v.val⟫| ∂areaMeasure (n-1) K := by
  let μ := areaMeasure (n-1) K
  let F (v u : U n) := |⟪u.val,v.val⟫|
  have hf : Continuous (Function.uncurry F) :=
    ((continuous_subtype_val.comp continuous_snd).inner
      (continuous_subtype_val.comp continuous_fst)).abs
  have hg : Continuous (fun v => ∫ u, F v u ∂μ) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := μ) hf isCompact_univ
  have hp (v : U n) : 0 < ∫ u, F v u ∂μ := by
    have hv : Continuous (F v) := (continuous_subtype_val.inner continuous_const).abs
    apply (integral_pos_iff_support_of_nonneg (fun _ => abs_nonneg _)
      (hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr
    simp only [Function.support,ne_eq,abs_eq_zero]
    exact pos_iff_ne_zero.mpr (areaMeasure_inner_ne_zero_ne_zero_of_nonempty_interior hn hK v)
  obtain ⟨b,hb,h⟩ := isCompact_univ.exists_forall_le' hg.continuousOn (fun v _ => hp v)
  exact ⟨b,hb,fun v => h v (mem_univ _)⟩

/-- With the reference body fixed, the diameter of the test body is
bounded by a constant times its first mixed volume. -/
theorem coercive (hn : 0 < n) (hK : (interior (K : Set (E n))).Nonempty) :
    ∃ b : ℝ, 0 < b ∧ ∀ X : ConvexBody (E n), ∀ x ∈ X, ∀ y ∈ X,
      ‖x-y‖ ≤ b * first K X := by
  obtain ⟨d,hd,hl⟩ := cosine_lower hn hK
  refine ⟨(2*n)/d,by positivity,?_⟩
  intro X x hx y hy
  let z := x-y
  have ht := first_nonneg K X
  by_cases hz : z = 0
  · rw [show x-y = 0 from hz,norm_zero]
    positivity
  let w : U n := ⟨‖z‖⁻¹ • z,by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩
  let μ := areaMeasure (n-1) K
  have hlow : ‖z‖ * d ≤ ∫ u : U n, |⟪u.val,z⟫| ∂μ := by
    refine (mul_le_mul_of_nonneg_left (hl w) (norm_nonneg _)).trans_eq ?_
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    change ‖z‖ * |⟪u.val,‖z‖⁻¹ • z⟫| = _
    rw [real_inner_smul_right,abs_mul,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hz)]
  let Y := (-y +ᵥ X) + (-x +ᵥ X)
  have hhigh : (∫ u : U n, |⟪u.val,z⟫| ∂μ) ≤ ∫ u, h Y u ∂μ := by
    have hi : Continuous (fun u : U n => |⟪u.val,z⟫|) :=
      (continuous_subtype_val.inner continuous_const).abs
    apply integral_mono (hi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((Convex.continuous_innerSupportFun_sphere Y).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    intro u
    have h₁ : x-y ∈ Y := by
      rw [← SetLike.mem_coe,coe_add,coe_vadd,coe_vadd]
      exact ⟨-y+x,⟨x,hx,rfl⟩,-x+x,⟨x,hx,rfl⟩,by abel_nf⟩
    have h₂ : y-x ∈ Y := by
      rw [← SetLike.mem_coe,coe_add,coe_vadd,coe_vadd]
      exact ⟨-y+y,⟨y,hy,rfl⟩,-x+y,⟨y,hy,rfl⟩,by abel_nf⟩
    change |⟪u.val,z⟫| ≤ Y.innerSupportFun u.val
    rw [real_inner_comm,abs_le']
    exact ⟨Y.inner_le_innerSupportFun u.val h₁,by
      rw [← inner_neg_left,show -z = y-x from neg_sub _ _]
      exact Y.inner_le_innerSupportFun u.val h₂⟩
  have he : (∫ u, h Y u ∂μ) = n * (first K X + first K X) := by
    have hfirst : first K Y = first K X + first K X := by
      unfold Y
      rw [first,mixedQuermassintegral_add_right hn]
      exact congrArg₂ (· + ·) (first_vadd _ _ _) (first_vadd _ _ _)
    rw [← hfirst,first_eq_pair hn,Dual.pair,mul_inv_cancel_left₀ (by positivity : (n:ℝ) ≠ 0)]
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  exact (hlow.trans hhigh).trans (he.trans_le (by apply le_of_eq; ring))

end Dar.Perturbed
