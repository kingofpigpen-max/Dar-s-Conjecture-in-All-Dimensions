module

public import Dar.Model

@[expose] public section

/-!
# From the Brunn–Minkowski bound on densities to area domination
-/

open MeasureTheory Set
open scoped Pointwise

namespace Dar

/-- Work at one direction of the common dominating measure. The
Euler equations and the density inequality force both densities to
be positive when the intersection has positive density. -/
theorem area_scalar {j : ℕ} {P : Bodies (j+1)} {w X Y T H u v : ℝ}
    (hj : 1 ≤ j) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w (j+1) P)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (ht : 0 ≤ T) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : H = u + v)
    (h₁ : X / (volume.real P.K / w) - (2*w-1)*u = T / P.volumes.sumVol)
    (h₂ : Y / (volume.real P.L / w) - (2*w-1)*v = T / P.volumes.sumVol)
    (hd : (X ^ (j : ℝ)⁻¹ + Y ^ (j : ℝ)⁻¹)^j ≤ T) :
    H ≤ (model.data w).D (j+1) ^ (1 / (2*w-1)) * min X Y := by
  have hA := P.posM.trans_le P.max_le.1
  have hB := P.posM.trans_le P.max_le.2
  have hS := P.volumes.sum_pos
  have he := model.best_bounds hw hw' (Nat.succ_pos j)
  have hD : 0 < (model.data w).D (j+1) := he.1.trans_le he.2.1
  have hw₀ : 0 < w := by linarith
  have hδ : 0 < 2*w-1 := by linarith
  have hroot := Real.rpow_le_rpow (by positivity) hd (inv_nonneg.mpr (Nat.cast_nonneg j))
  rw [Real.pow_rpow_inv_natCast (by positivity) (by omega : j ≠ 0)] at hroot
  rcases le_or_gt H 0 with h | h
  · exact h.trans (mul_nonneg (Real.rpow_nonneg hD.le _) (le_min hx hy))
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
    linarith only [h₁,h₂,mul_pos hδ h,congrArg (fun a => (2*w-1)*a) hs]
  have hx' : 0 < X := by
    apply lt_of_le_of_ne hx
    rintro rfl
    rw [zero_div] at h₁
    linarith only [h₁,div_pos ht' hS,mul_nonneg hδ.le hu]
  have hy' : 0 < Y := by
    apply lt_of_le_of_ne hy
    rintro rfl
    rw [zero_div] at h₂
    linarith only [h₂,div_pos ht' hS,mul_nonneg hδ.le hv]
  have hc : 0 < w^w * (1-w)^(1-w) := mul_pos (Real.rpow_pos_of_pos hw₀ _)
    (Real.rpow_pos_of_pos (sub_pos.mpr hw') _)
  have hprod := density_product hj hw hw' hx' hy' ht hroot
  have hs₀ := scalar_of_variation hw hw' hA hB ht' hS hu hv hs h₁ h₂
  have ha := hp.attained
  change _ = P.volumes.quotient w (j+1) at ha
  rw [DarVolumes.quotient, show P.volumes.maxVol = 1 from hp.normalized, Real.one_rpow, mul_one] at ha
  rw [← div_one ((model.data w).D (j+1))]
  exact projection_facet_bound hw (lt_min hx' hy') zero_lt_one hD
    (projection_facet_power hc P.volumes.prod_pos
      (mul_nonneg hx hy) ht' hS zero_lt_one hs₀ (by rw [one_mul]; exact hprod) ha)

end Dar
