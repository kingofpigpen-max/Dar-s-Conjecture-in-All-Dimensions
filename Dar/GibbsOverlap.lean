module

public import Dar.GibbsSection

@[expose] public section

/-!
# Comparison of intersecting central sections

The second difference of the depth is independent of the supporting
slope. Thus any two ellipsoids centered well inside their sections at
the same point are comparable. This avoids selecting an auxiliary
ellipsoid measurably.
-/

open Module Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace
namespace Dar.Gibbs
open Competitor

noncomputable def patchWidth (n : ℕ) := 2 * width n * (4*height n+1)
noncomputable def ratio (n : ℕ) := 2 * patchWidth n / (innerSize n / 4)
noncomputable def factorRatio (n : ℕ) := (max 1 ((ratio n)^2))^n
noncomputable def rangeBound (n : ℕ) :=
  max (2 * patchWidth n * ratio n)
    (ratio n * (height n / (innerSize n / 4)))

theorem patchWidth_pos (n : ℕ) : 0 < patchWidth n := by
  have := width_pos n
  have := height_pos n
  unfold patchWidth
  positivity

theorem ratio_pos (n : ℕ) : 0 < ratio n := by
  have := innerSize_pos n
  have := patchWidth_pos n
  unfold ratio
  positivity

theorem factorRatio_pos (n : ℕ) : 0 < factorRatio n := by
  unfold factorRatio
  positivity

theorem rangeBound_pos (n : ℕ) : 0 < rangeBound n := by
  have := ratio_pos n
  have := patchWidth_pos n
  unfold rangeBound
  positivity

variable {n : ℕ} {F : E n → ℝ} {h : ℝ} {x y z : E n}

theorem second_excess (F : E n → ℝ) (h : ℝ) (u y v z x w : E n) :
    excess F h v z (x+w) + excess F h v z (x-w) =
      excess F h u y (x+w) + excess F h u y (x-w) +
        2 * (excess F h v z x - excess F h u y x) := by
  simp only [excess,inner_add_right,inner_sub_right]
  ring

theorem det_pos {A : E n →L[ℝ] E n} (ha : A.IsPositive) (hi : A.IsInvertible) :
    0 < A.det := by
  apply lt_of_le_of_ne (positive_det ha.toLinearMap)
  have he : A.toLinearMap ∘ₗ A.inverse.toLinearMap = LinearMap.id :=
    LinearMap.ext fun x => (hi.inverse_apply_eq.mp rfl).symm
  have ht := congrArg LinearMap.det he
  rw [LinearMap.det_comp,LinearMap.det_id] at ht
  exact fun hz => zero_ne_one (by rw [← hz,zero_mul] at ht; exact ht)

private theorem det_bound {A B : E n →L[ℝ] E n} (ha : A.IsPositive) (hb : B.IsPositive)
    {c : ℝ} (hc : 0 ≤ c) (he : ∀ x, ‖A x‖ ≤ c * ‖B x‖) :
    A.det ≤ c^n * B.det := by
  have ht (T : E n →L[ℝ] E n) (hp : T.IsPositive) :
      (T.toLinearMap ∘ₗ T.toLinearMap).IsPositive := by
    have hm := LinearMap.isPositive_one.adjoint_conj T.toLinearMap
    rw [hp.toLinearMap.isSymmetric.adjoint_eq] at hm
    exact hm
  have h := Wedge.det_mono (ht A ha) ((ht B hb).smul_of_nonneg (sq_nonneg c))
    (fun v => by
      change ⟪A (A v),v⟫ ≤ ⟪c^2 • B (B v),v⟫
      rw [real_inner_smul_left,ha.inner_left_eq_inner_right,hb.inner_left_eq_inner_right,
        real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (he v) 2)
  rw [LinearMap.det_smul,LinearMap.det_comp,LinearMap.det_comp,finrank_euclideanSpace,
    Fintype.card_fin,← sq,← sq,← pow_mul,mul_comm 2,pow_mul,← mul_pow] at h
  exact (sq_le_sq₀ (positive_det ha.toLinearMap)
    (mul_nonneg (pow_nonneg hc n) (positive_det hb.toLinearMap))).mp h

namespace Potential

variable [NeZero n] (H : Potential F) (hh : 0 < h)
include H hh

theorem width_bound (y : E n)
    (he : excess F h (gradient F y) y x ≤ 4 * height n) :
    ‖(axis F h (gradient F y)).inverse (x-center F h (gradient F y))‖ ≤ patchWidth n :=
  ((H.normalized hh (H.minimizes y)).general_bound x).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left he _) (by have := width_pos n; positivity))

theorem overlap (hy : Patch F h (gradient F y) y x)
    (hz : Patch F h (gradient F z) z x) (v : E n) :
    ‖axis F h (gradient F y) v‖ ≤ ratio n * ‖axis F h (gradient F z) v‖ := by
  have h₁ := H.normalized hh (H.minimizes y)
  have h₂ := H.normalized hh (H.minimizes z)
  unfold ratio
  rw [div_mul_eq_mul_div]
  apply test_norm (by have := innerSize_pos n; positivity) (by have := patchWidth_pos n; positivity)
  intro w hw
  let d := axis F h (gradient F y) w
  have hu : excess F h (gradient F z) z (x+d) ≤ 4 * height n := by
    have hx := hy (-w) (by rwa [norm_neg])
    rw [map_neg,← sub_eq_add_neg] at hx
    linarith only [h₁.nonneg x,h₂.nonneg (x-d),hz.depth,hy w hw,hx,
      second_excess F h (gradient F y) y (gradient F z) z x d]
  have ht := H.width_bound hh z hu
  have hs := H.width_bound hh z (show excess F h (gradient F z) z x ≤ 4 * height n by
    linarith [hz.depth,height_pos n])
  have he : ‖(axis F h (gradient F z)).inverse d‖ ≤ 2 * patchWidth n := by
    rw [show d = (x+d-center F h (gradient F z))-(x-center F h (gradient F z)) by abel,
      map_sub,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add ht hs)
  rw [h₁.inner,real_inner_comm]
  exact (h₂.dual d v).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

theorem overlap_det (hy : Patch F h (gradient F y) y x)
    (hz : Patch F h (gradient F z) z x) :
    (axis F h (gradient F y)).det ≤ (ratio n)^n * (axis F h (gradient F z)).det :=
  det_bound (H.axis_pos hh _) (H.axis_pos hh _) (ratio_pos n).le (H.overlap hh hy hz)

theorem overlap_factor (hy : Patch F h (gradient F y) y x)
    (hz : Patch F h (gradient F z) z x) (w : E n) :
    factor (axis F h (gradient F y)) (fderiv ℝ (gradient F) w) h ≤
      factorRatio n * factor (axis F h (gradient F z)) (fderiv ℝ (gradient F) w) h := by
  have h₁ := (H.axis_pos hh (gradient F y)).toLinearMap
  have h₂ := (H.axis_pos hh (gradient F z)).toLinearMap
  have h₃ := (positive_hessian H.convex H.diff w).toLinearMap.smul_of_nonneg (inv_nonneg.mpr hh.le)
  have ht := Wedge.det_scale_le h₁ h₂ h₃ (c := (ratio n)^2)
    (fun v => by rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (H.overlap hh hy hz v) 2)
  rw [LinearMap.smul_comp,LinearMap.comp_smul,LinearMap.smul_comp,LinearMap.comp_smul,
    finrank_euclideanSpace,Fintype.card_fin] at ht
  exact ht

theorem reverse_image (hy : Patch F h (gradient F y) y x)
    (hz : Patch F h (gradient F z) z x) :
    ‖(axis F h (gradient F z)).inverse (y-x)‖ ≤ rangeBound n ∧
    ‖axis F h (gradient F z) (gradient F y-gradient F x)‖ ≤ rangeBound n * h := by
  have h₁ := H.normalized hh (H.minimizes y)
  have h₂ := H.normalized hh (H.minimizes z)
  constructor
  · have hu := H.width_bound hh y (show excess F h (gradient F y) y x ≤ 4 * height n by
      linarith [hy.depth,height_pos n])
    have hv := H.width_bound hh y (show excess F h (gradient F y) y y ≤ 4 * height n by
      rw [h₁.zero]; have := height_pos n; positivity)
    have hm : ‖(axis F h (gradient F y)).inverse (y-x)‖ ≤ 2 * patchWidth n := by
      rw [show y-x = (y-center F h (gradient F y))-(x-center F h (gradient F y)) by abel,
        map_sub,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add hv hu)
    refine le_trans ?_ (le_max_left _ _)
    rw [← div_one (2 * patchWidth n * ratio n)]
    apply test_norm one_pos (by have := patchWidth_pos n; have := ratio_pos n; positivity)
    intro v hv'
    let a := (axis F h (gradient F z)).inverse v
    have ht := H.overlap hh hy hz a
    rw [show axis F h (gradient F z) a = v from h₂.cancel v] at ht
    have ht' := ht.trans (mul_le_of_le_one_right (ratio_pos n).le hv')
    rw [← show axis F h (gradient F z) a = v from h₂.cancel v,← h₂.inner,h₂.cancel]
    exact (h₁.dual _ _).trans (mul_le_mul hm ht' (norm_nonneg _)
      (by have := patchWidth_pos n; positivity))
  · have hg := H.patch_gradient hh (H.minimizes y)
      (by have := innerSize_pos n; positivity : 0 < innerSize n/4) (height_pos n).le hy
    rw [← norm_neg,← map_neg,neg_sub]
    refine (H.overlap hh hz hy _).trans ?_
    exact (mul_le_mul_of_nonneg_left hg (ratio_pos n).le).trans
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le))

end Potential
end Dar.Gibbs
