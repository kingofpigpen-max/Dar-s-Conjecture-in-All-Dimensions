module

public import Dar.AreaComparison
public import Dar.PerturbedArea

@[expose] public section

/-!
# The density estimate with the extra terms in the variation

The scalar argument uses only one-sided Euler inequalities. In the
perturbed problem the effective volumes are obtained by dividing by
the two coefficients in front of the surface area measures.
-/

open MeasureTheory Set Filter Topology ConvexBody
open scoped Pointwise ENNReal

namespace Dar.Perturbed
open Competitor

section Density

variable {j : ℕ} {w X Y T H u v A B s : ℝ}

theorem density_bound (hj : 1 ≤ j) (hw : 1/2 < w) (hw' : w < 1)
    (hA : 0 < A) (hB : 0 < B) (hs : 0 < s)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (ht : 0 ≤ T) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hH : H = u+v) (h₁ : T/s + (2*w-1)*u ≤ X/(A/w))
    (h₂ : T/s + (2*w-1)*v ≤ Y/(B/w))
    (hd : (X ^ (j : ℝ)⁻¹ + Y ^ (j : ℝ)⁻¹)^j ≤ T) :
    H ≤ (c w^(j+1)*s/(A*B)^w) ^ (1/(2*w-1))*min X Y := by
  have hw₀ : 0 < w := by linarith
  have hδ : 0 < 2*w-1 := by linarith
  have hc : 0 < c w := mul_pos (Real.rpow_pos_of_pos hw₀ _)
    (Real.rpow_pos_of_pos (sub_pos.mpr hw') _)
  have hE : 0 < c w^(j+1)*s/(A*B)^w := by positivity
  rcases le_or_gt H 0 with h | h
  · exact h.trans (mul_nonneg (Real.rpow_nonneg hE.le _) (le_min hx hy))
  have ht' : 0 < T := by
    by_contra! hzero
    obtain rfl := ht.antisymm hzero
    have hz : X = 0 ∧ Y = 0 := by
      by_contra hn
      have hne : 0 < X ∨ 0 < Y := by grind
      have hn' : 0 < (X ^ (j : ℝ)⁻¹ + Y ^ (j : ℝ)⁻¹)^j := by
        rcases hne with hne|hne <;> positivity
      exact hd.not_gt hn'
    rw [hz.1,zero_div,zero_div] at h₁
    rw [hz.2,zero_div,zero_div] at h₂
    rw [hH] at h
    linarith only [h₁,h₂,mul_pos hδ h]
  have hz := div_pos ht' hs
  have hx' : 0 < X := by
    apply lt_of_le_of_ne hx
    rintro rfl
    rw [zero_div] at h₁
    linarith only [h₁,hz,mul_nonneg hδ.le hu]
  have hy' : 0 < Y := by
    apply lt_of_le_of_ne hy
    rintro rfl
    rw [zero_div] at h₂
    linarith only [h₂,hz,mul_nonneg hδ.le hv]
  have hroot := Real.rpow_le_rpow (by positivity) hd (inv_nonneg.mpr (Nat.cast_nonneg j))
  rw [Real.pow_rpow_inv_natCast (by positivity) (by omega : j ≠ 0)] at hroot
  have hprod := density_product hj hw hw' hx' hy' ht hroot
  have hb : T/s * H ^ (2*w-1) ≤ c w * (X*Y/(A*B)) ^ w := by
    apply scalar_bound hw hw' hz h.le
    calc
      _ ≤ (T/s+(2*w-1)*u)*(T/s+(2*w-1)*v) := by
        rw [hH]
        nlinarith only [mul_nonneg (sq_nonneg (2*w-1)) (mul_nonneg hu hv)]
      _ ≤ X/(A/w)*(Y/(B/w)) := mul_le_mul h₁ h₂ (by positivity) (by positivity)
      _ = _ := by field_simp
  rw [← div_one (c w ^ (j+1)*s/(A*B)^w)]
  exact projection_facet_bound hw (lt_min hx' hy') zero_lt_one hE
    (projection_facet_power hc (mul_pos hA hB) (mul_nonneg hx hy) ht' hs zero_lt_one
      hb (by rw [one_mul]; exact hprod) rfl)

end Density

variable {n : ℕ} {ε : ℝ} {K₀ L₀ K L : ConvexBody (E n)}

noncomputable def factor (w ε : ℝ) (K₀ L₀ K L : ConvexBody (E n)) :=
  let a := prefactor w ε K L
  let s := (ratio w ε K₀ L₀ K L)⁻¹
  let A := w*volume.real (K : Set (E n))/a
  let B := w*volume.real (L : Set (E n))/a
  (c w^n*s/(A*B)^w)^(1/(2*w-1)) / (v K*v L)^w

theorem Normalized.prefactor_pos (h : Normalized K L) (hw : 1/2 < w) (hε : 0 ≤ ε) :
    0 < prefactor w ε K L :=
  add_pos_of_pos_of_nonneg (mul_pos (by linarith)
    (Real.rpow_pos_of_pos (mul_pos (v_pos h.left) (v_pos h.right)) _))
      (mul_nonneg hε (Real.sqrt_nonneg _))

theorem Minimizer.ratio_pos (h : Minimizer w ε K₀ L₀ K L) (hn : 0 < n) :
    0 < ratio w ε K₀ L₀ K L :=
  div_pos h.positive ((pow_pos (h.toNormalized.v_Z_pos hn ε) n).trans_eq (v_pow hn _))

end Dar.Perturbed
