module

public import Dar.SmoothRegular

@[expose] public section

/-!
# Approximation with regular zero level

The displacement of the approximating body is chosen after smoothing
the support function. It leaves the radius of the ball summand fixed.
-/

open Metric Set ConvexBody Filter Topology Module TauCeti
open scoped RealInnerProductSpace Manifold Pointwise ContDiff
namespace Dar.Boundary.Smoothing
open Competitor Forms.Projective Forms.Projective.Pole

variable {m n : ℕ} {s t : ℝ}

theorem gap_continuous (H Z : ConvexBody (E m)) : Continuous (gap H Z) :=
  (Convex.continuous_innerSupportFun_sphere Z).sub (Convex.continuous_innerSupportFun_sphere H)

theorem gap_change (Y X H Z : ConvexBody (E m)) (hs : 0 ≤ s) (ht : 0 ≤ t) (u : U m) :
    |gap (Y+s • unitBall m) (X+t • unitBall m) u - gap H Z u - (t-s)| ≤
      dist X Z + dist Y H := by
  have hx := Convex.abs_supportFun_sub_le_dist X Z u
  have hy := Convex.abs_supportFun_sub_le_dist Y H u
  simp only [Convex.supportFun_eq_innerSupportFun,abs_le] at hx hy
  simp only [gap,innerSupportFun_add,innerSupportFun_smul hs,innerSupportFun_smul ht,
    innerSupportFun_unitBall,mem_sphere_zero_iff_norm.mp u.property,mul_one,abs_le]
  constructor <;> linarith

theorem translate_dist (Y : ConvexBody (E m)) (a : E m) : dist (a +ᵥ Y) Y ≤ ‖a‖ := by
  rw [dist_eq_sSup_closedBall_abs_supportFun_sub]
  apply csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _)
  rintro _ ⟨g,hg,rfl⟩
  let x := (InnerProductSpace.toDual ℝ (E m)).symm g
  have hx : ‖x‖ ≤ 1 := by simpa [x] using mem_closedBall_zero_iff.mp hg
  have hxe : g = InnerProductSpace.toDual ℝ (E m) x :=
    ((InnerProductSpace.toDual ℝ (E m)).apply_symm_apply g).symm
  change |(a +ᵥ Y).supportFun g - Y.supportFun g| ≤ _
  rw [hxe,← innerSupportFun_eq_supportFun_toDual,← innerSupportFun_eq_supportFun_toDual,
    innerSupportFun_vadd,add_sub_cancel_right]
  exact (abs_real_inner_le_norm a x).trans (mul_le_of_le_one_right (norm_nonneg a) hx)

theorem translate_sum (Y B : ConvexBody (E m)) (a : E m) :
    a +ᵥ (Y+B) = (a +ᵥ Y)+B := by
  apply eq_iff_forall_innerSupportFun_sphere_eq.mpr
  intro u
  rw [innerSupportFun_vadd,innerSupportFun_add,innerSupportFun_add,innerSupportFun_vadd,add_assoc]

variable [Fact (finrank ℝ (E (n+1+1)) = n+1+1)]
  (o : Orientation ℝ (E (n+1+1)) (Fin (n+1+1)))
  {Z : ConvexBody (E (n+1+1))}

include o in
theorem regular_approximation (Y : ConvexBody (E (n+1+1))) (hs : 0 < s) (hZ : Z.IsC2Plus) :
    ∃ B : ℕ → ConvexBody (E (n+1+1)), Tendsto B atTop (𝓝 Y) ∧
      ∀ i, let H := B i+s • unitBall (n+1+1)
           SmoothAway H.innerSupportFun ∧ H.IsC2Plus ∧
           ∀ u, onSphere (Z.innerSupportFun-H.innerSupportFun) u = 0 →
             mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere (Z.innerSupportFun-H.innerSupportFun)) u ≠ 0 := by
  obtain ⟨W,hW,hw⟩ := approximation Y hs
  obtain ⟨ε,-,hp,hε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose a ha hr using fun i => regular_translation o (W i+s • unitBall (n+1+1)) hZ (hp i)
  refine ⟨fun i => a i +ᵥ W i,?_,?_⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    have ht := hε.add (tendsto_iff_dist_tendsto_zero.mp hW)
    rw [zero_add] at ht
    exact squeeze_zero (fun _ => dist_nonneg) (fun i =>
      (dist_triangle _ (W i) Y).trans (add_le_add_left
        ((translate_dist _ _).trans (ha i).le) _)) ht
  intro i
  have h := translated_smooth (hw i).1 (a i)
  have hc := parallel_positive h hs
  refine ⟨parallel_smooth h hs,hc,?_⟩
  have hr' := hr i
  rw [translate_sum] at hr'
  exact hr' hc

end Dar.Boundary.Smoothing
