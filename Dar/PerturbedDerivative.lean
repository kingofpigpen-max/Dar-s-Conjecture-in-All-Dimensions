module

public import Dar.Perturbed
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# First variation of the penalized denominator

Work with the product of the two volume radii as a single scalar.
An upper bound on the overlap gives a lower bound on the denominator,
including for variations of either sign.
-/

open Filter Topology

namespace Dar.Perturbed

noncomputable def denominator (w ε x m F : ℝ) :=
  x ^ w * m ^ (-(2*w-1)) - ε * (F - 2 * Real.sqrt x)

variable {n : ℕ} {w ε x b m F d q g s R ℓ : ℝ} {X : ℝ → ℝ}

theorem product_derivative (_hn : 0 < n) (h₀ : 0 < X 0) (hX : HasDerivAt X d 0) (b : ℝ) :
    HasDerivAt (fun t => (X t) ^ (n:ℝ)⁻¹ * b)
      (X 0 ^ (n:ℝ)⁻¹ * b * ((d / n) / X 0)) 0 := by
  have hh := (hX.rpow_const (p := (n:ℝ)⁻¹) (Or.inl h₀.ne')).mul_const b
  rw [Real.rpow_sub_one h₀.ne'] at hh
  convert hh using 1
  ring

theorem denominator_derivative (hx : 0 < x) (h₀ : X 0 = x) (hX : HasDerivAt X (x*d) 0)
    (w ε q F g : ℝ) :
    HasDerivAt (fun t => denominator w ε (X t) (1+t*q) (F+t*g))
      ((w*x^w + ε*Real.sqrt x)*d - (2*w-1)*x^w*q - ε*g) 0 := by
  have he : X 0 ≠ 0 := h₀.trans_ne hx.ne'
  have hm := (((hasDerivAt_id' (0:ℝ)).mul_const q).const_add 1).rpow_const
    (p := -(2*w-1)) (Or.inl (by simp))
  have hr := hX.sqrt he
  rw [h₀,show x*d / (2*Real.sqrt x) = Real.sqrt x*d/2 by
    have hp := Real.sqrt_pos.mpr hx
    field_simp
    nlinarith only [congrArg (fun a : ℝ => a*d) (Real.sq_sqrt hx.le)]] at hr
  have hf := ((hasDerivAt_id' (0:ℝ)).mul_const g).const_add F
  have hh := ((hX.rpow_const (p := w) (Or.inl he)).mul hm).sub
    ((hf.sub (hr.const_mul 2)).const_mul ε)
  simp only [h₀,zero_mul,add_zero,Real.one_rpow,Real.rpow_sub_one hx.ne',one_mul,mul_one] at hh
  convert hh using 1
  · rfl
  rw [show x*d*w*(x^w/x) = d*w*x^w from by
    rw [show x*d*w=d*w*x by ring, mul_assoc, mul_div_cancel₀ _ hx.ne']]
  ring

theorem denominator_stationary (hx : 0 < x) (h₀ : X 0 = x) (hX : HasDerivAt X (x*d) 0)
    (hbase : denominator w ε x 1 F = R*s)
    (hbound : ∀ᶠ t in 𝓝 (0:ℝ), denominator w ε (X t) (1+t*q) (F+t*g) ≤ R*(s+t*ℓ)) :
    (w*x^w + ε*Real.sqrt x)*d = R*ℓ + (2*w-1)*x^w*q + ε*g := by
  let f (t : ℝ) := denominator w ε (X t) (1+t*q) (F+t*g) - R*(s+t*ℓ)
  have hm : IsLocalMax f 0 := by
    filter_upwards [hbound] with t ht
    change f t ≤ f 0
    unfold f
    rw [h₀,zero_mul,zero_mul,zero_mul,add_zero,add_zero,add_zero,hbase,sub_self]
    exact sub_nonpos.mpr ht
  have hd := (denominator_derivative hx h₀ hX w ε q F g).sub
    ((((hasDerivAt_id' (0:ℝ)).mul_const ℓ).const_add s).const_mul R)
  have h := hm.hasDerivAt_eq_zero hd
  linarith

end Dar.Perturbed
