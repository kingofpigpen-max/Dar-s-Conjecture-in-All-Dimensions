module

public import Dar.PerturbedDerivative

@[expose] public section

/-!
# Differentiating the comparison along a sequence

Only a sequence of times with a suitable bound on the overlap is
needed. The first mixed volumes in the penalty decrease under the
inward variations, so we keep them fixed in the scalar comparison.
-/

open Filter Topology Set

namespace Dar.Boundary
open Perturbed

variable {X Y S : ℝ → ℝ} {a b s w ε q A B H : ℝ}
  {τ : ℕ → ℝ} {n : ℕ}

private theorem compare_slopes {f g : ℝ → ℝ} {x y : ℝ}
    (hf : HasDerivWithinAt f x (Ici 0) 0) (hg : HasDerivWithinAt g y (Ici 0) 0)
    (he : f 0 = g 0) (hτ : ∀ i, 0 < τ i) (ht : Tendsto τ atTop (𝓝 0))
    (hle : ∀ᶠ i in atTop, f (τ i) ≤ g (τ i)) : x ≤ y := by
  have h : Tendsto τ atTop (𝓝[Ici 0 \ {(0 : ℝ)}] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun i => ⟨(hτ i).le, (hτ i).ne'⟩⟩
  apply le_of_tendsto_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hf).comp h)
    ((hasDerivWithinAt_iff_tendsto_slope.mp hg).comp h)
  filter_upwards [hle] with i hi
  simp only [Function.comp_apply, slope_def_field, sub_zero, he]
  exact div_le_div_of_nonneg_right (sub_le_sub hi le_rfl) (hτ i).le

private theorem root_deriv (ha : 0 < a) (hX₀ : X 0 = a)
    (hX : HasDerivWithinAt X (-A) (Ici 0) 0) (n : ℕ) :
    HasDerivWithinAt (fun t => (X t) ^ (n:ℝ)⁻¹)
      (a ^ (n:ℝ)⁻¹ * (-A / a / n)) (Ici 0) 0 := by
  have h := hX.rpow_const (p := (n:ℝ)⁻¹) (Or.inl (hX₀.trans_ne ha.ne'))
  rw [hX₀, Real.rpow_sub_one ha.ne'] at h
  convert h using 1
  ring

private theorem denominator_deriv {x d : ℝ} (hx : 0 < x) (h₀ : X 0 = x)
    (hX : HasDerivWithinAt X (x*d) (Ici 0) 0) (w ε q F : ℝ) :
    HasDerivWithinAt (fun t => denominator w ε (X t) (1-t*q) F)
      ((w*x^w + ε*Real.sqrt x)*d + (2*w-1)*x^w*q) (Ici 0) 0 := by
  have he := h₀.trans_ne hx.ne'
  have hm := (((hasDerivAt_id' (0:ℝ)).mul_const q).const_sub 1).hasDerivWithinAt
    (s := Ici 0) |>.rpow_const (p := -(2*w-1)) (Or.inl (by simp))
  have hr := hX.sqrt he
  rw [h₀, show x*d / (2*Real.sqrt x) = Real.sqrt x*d/2 by
    have hp := Real.sqrt_pos.mpr hx
    field_simp
    nlinarith only [congrArg (fun a : ℝ => a*d) (Real.sq_sqrt hx.le)]] at hr
  have hh := ((hX.rpow_const (p := w) (Or.inl he)).mul hm).sub
    ((hr.const_mul 2).const_sub F |>.const_mul ε)
  simp only [h₀, zero_mul, sub_zero, Real.one_rpow, Real.rpow_sub_one hx.ne',
    one_mul, mul_one] at hh
  convert hh using 1
  · rfl
  rw [show x*d*w*(x^w/x) = d*w*x^w from by
    rw [show x*d*w=d*w*x by ring, mul_assoc, mul_div_cancel₀ _ hx.ne']]
  ring

/-- The scalar form of the first variation with a bound on the
overlap radius along a sequence of positive times. -/
theorem scalar_lower {x D F : ℝ}
    (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (hX₀ : X 0 = a) (hY₀ : Y 0 = b) (hS₀ : S 0 = s)
    (hX : HasDerivWithinAt X (-A) (Ici 0) 0) (hY : HasDerivWithinAt Y (-B) (Ici 0) 0)
    (hS : HasDerivWithinAt S (-H) (Ici 0) 0)
    (hx : a ^ (n:ℝ)⁻¹ * b ^ (n:ℝ)⁻¹ = x) (hD : denominator w ε x 1 F = D)
    (hτ : ∀ i, 0 < τ i) (ht : Tendsto τ atTop (𝓝 0))
    (hbound : ∀ᶠ i in atTop,
      s ^ (n:ℝ)⁻¹ * denominator w ε
        (X (τ i) ^ (n:ℝ)⁻¹ * Y (τ i) ^ (n:ℝ)⁻¹) (1-τ i*q) F ≤ S (τ i) ^ (n:ℝ)⁻¹ * D) :
    D/s * H + (2*w-1)*x^w*(n*q) ≤
      (w*x^w + ε*Real.sqrt x)/a * A + (w*x^w + ε*Real.sqrt x)/b * B := by
  let G (t : ℝ) := X t ^ (n:ℝ)⁻¹ * Y t ^ (n:ℝ)⁻¹
  let d := -A/a/n + -B/b/n
  have hx' : 0 < x := hx ▸ mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)
  have hg₀ : G 0 = x := by unfold G; rw [hX₀, hY₀, hx]
  have hg : HasDerivWithinAt G (x*d) (Ici 0) 0 := by
    have h := (root_deriv ha hX₀ hX n).mul (root_deriv hb hY₀ hY n)
    rw [hX₀, hY₀] at h
    rw [←hx]
    convert h using 1
    unfold d
    ring
  have hl := (denominator_deriv hx' hg₀ hg w ε q F).const_mul (s ^ (n:ℝ)⁻¹)
  have hr := (root_deriv hs hS₀ hS n).mul_const D
  have hle := compare_slopes hl hr (by rw [hg₀, zero_mul, sub_zero, hD, hS₀]) hτ ht hbound
  rw [mul_assoc (s ^ (n:ℝ)⁻¹) _ D] at hle
  have hl' := le_of_mul_le_mul_left hle (Real.rpow_pos_of_pos hs _)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := mul_le_mul_of_nonneg_right hl' hn'.le
  unfold d at h
  simp only [add_mul, mul_assoc, div_mul_cancel₀ _ hn'.ne'] at h
  rw [mul_comm D (n:ℝ), ←mul_assoc (-H/s/(n:ℝ)), div_mul_cancel₀ _ hn'.ne'] at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

end Dar.Boundary
