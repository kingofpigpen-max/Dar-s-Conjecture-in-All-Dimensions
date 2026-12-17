module

public import Dar.ConeChange

@[expose] public section

/-!
# Transport of boundary area

For a normal-preserving boundary bijection the radial correction in
the determinant cancels the support heights in the cone integrals.
Thus the ambient determinant gives the area multiplier whenever the
ambient differential preserves the normal covector.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal
namespace Dar.Boundary
open Competitor

variable {n : ℕ} [NeZero n] {K L Y Z : ConvexBody (E n)} {s t : ℝ} {c : ℝ≥0}
  {F : E n → E n} {D : E n → E n →L[ℝ] E n}

private theorem weight_on_frontier (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) {x : E n}
    (hx : x ∈ frontier (K : Set (E n))) :
    ⟪rollingNormal Y s x,x⟫ = ⟪(normal K x).val,x⟫ := by
  subst K
  rw [rollingNormal_on_frontier hs ⟨0,hi⟩ hx]

theorem surface_integral_cone (hn : 2 ≤ n) (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) (f : E n → ℝ) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ x ∈ frontier (K : Set (E n)), ‖f x‖ ≤ C) :
    (∫ a in (K : Set (E n)), f (radial K a) / ⟪rollingNormal Y s (radial K a),radial K a⟫) =
      (n : ℝ)⁻¹ * ∫ x, f x ∂surf K := by
  let H := fun x => ⟪rollingNormal Y s x,x⟫
  have hc : Continuous H := (rollingNormal_lipschitz Y s).continuous.inner continuous_id
  have hp (x) (hx : x ∈ frontier (K : Set (E n))) : 0 < H x := by
    rw [show H x = _ from weight_on_frontier hi hs he hx]
    exact normal_inner_pos hi hx
  have hd : ContinuousOn (fun x => (H x)⁻¹) (frontier (K : Set (E n))) :=
    hc.continuousOn.inv₀ fun x hx => (hp x hx).ne'
  obtain ⟨A,hA⟩ := (K.isCompact.of_isClosed_subset isClosed_frontier
    K.isClosed.frontier_subset).exists_bound_of_continuousOn hd
  obtain ⟨B,hB⟩ := hb
  have hb' : ∃ C : ℝ, ∀ x ∈ frontier (K : Set (E n)), ‖f x / H x‖ ≤ C := by
    refine ⟨‖B‖ * A,fun x hx => ?_⟩
    rw [div_eq_mul_inv,norm_mul]
    exact mul_le_mul ((hB x hx).trans (Real.le_norm_self B)) (hA x hx)
      (norm_nonneg _) (norm_nonneg _)
  refine (cone_integral hn hi (fun x => f x / H x) (hf.div hc.measurable) hb').trans ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_frontier K] with x hx
  rw [←show H x = _ from weight_on_frontier hi hs he hx,mul_div_cancel₀ _ (hp x hx).ne']

theorem surface_change (hn : 2 ≤ n)
    (hi : (0 : E n) ∈ interior (K : Set (E n))) (hj : (0 : E n) ∈ interior (L : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) (ht : 0 < t) (he' : L = Z+t • unitBall n)
    (hf : LipschitzOnWith c F (frontier (K : Set (E n)))) (hm : Measurable F)
    (hb : BijOn F (frontier (K : Set (E n))) (frontier (L : Set (E n))))
    (hN : ∀ x ∈ frontier (K : Set (E n)), normal L (F x) = normal K x)
    (hd : ∀ᵐ x ∂surf K, HasFDerivAt F (D x) x)
    (hp : ∀ᵐ x ∂surf K, ∀ v, ⟪(normal K x).val,D x v⟫ = ⟪(normal K x).val,v⟫)
    (hD : Measurable (fun x => (D x).det))
    (hB : ∃ C : ℝ, ∀ x ∈ frontier (K : Set (E n)), ‖(D x).det‖ ≤ C)
    (f : E n → ℝ) (hfm : Measurable f)
    (hfb : ∃ C : ℝ, ∀ x ∈ frontier (L : Set (E n)), ‖f x‖ ≤ C) :
    (∫ x, f x ∂surf L) = ∫ x, |(D x).det| * f (F x) ∂surf K := by
  let g := fun x => |(D x).det| * f (F x)
  have hgm : Measurable g := hD.norm.mul (hfm.comp hm)
  have hgb : ∃ C : ℝ, ∀ x ∈ frontier (K : Set (E n)), ‖g x‖ ≤ C := by
    obtain ⟨A,hA⟩ := hB
    obtain ⟨B,hB'⟩ := hfb
    refine ⟨‖A‖ * B,fun x hx => ?_⟩
    change ‖|(D x).det| * f (F x)‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs,abs_abs,←Real.norm_eq_abs]
    exact mul_le_mul ((hA x hx).trans (Real.le_norm_self A)) (hB' _ (hb.mapsTo hx))
      (norm_nonneg _) (norm_nonneg _)
  apply mul_left_cancel₀ (inv_ne_zero (by positivity : (n : ℝ) ≠ 0))
  rw [←surface_integral_cone hn hj ht he' f hfm hfb,
    ←surface_integral_cone hn hi hs he g hgm hgb]
  refine (cone_change hn hi hj hs he hf hb hd hp
    (fun x => f x / ⟪rollingNormal Z t x,x⟫)).trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae (show ∀ᵐ a : E n ∂volume, a ≠ 0 by simp [ae_iff])] with a ha
  have hx := radial_mem_frontier hi ha
  have hy := hb.mapsTo hx
  let x := radial K a
  let u := (normal K x).val
  have h₁ : 0 < ⟪u,x⟫ := normal_inner_pos hi hx
  have h₂ : 0 < ⟪u,F x⟫ := by
    have h := normal_inner_pos hj hy
    rw [hN _ hx] at h
    exact h
  rw [weight_on_frontier hi hs he hx,weight_on_frontier hj ht he' hy,hN _ hx]
  change |(⟪u,x⟫⁻¹ * ⟪u,F x⟫) * (D x).det| * (f (F x) / ⟪u,F x⟫) =
    |(D x).det| * f (F x) / ⟪u,x⟫
  rw [abs_mul,abs_of_pos (mul_pos (inv_pos.mpr h₁) h₂)]
  field_simp

end Dar.Boundary
