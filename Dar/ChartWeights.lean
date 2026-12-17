module

public import Dar.ChartReference
public import Dar.ScalarChart

@[expose] public section

open Set MeasureTheory ConvexBody
open scoped Pointwise ENNReal

namespace Dar.Boundary.Chart
open Competitor Perturbed

variable {n j : ℕ} {a b : ℝ}

/-!
# The weighted bound for area densities

Translations place the origin in the two interiors. Dilations introduce
the two weights, since the degree of the area measure equals the
denominator of the root in the density inequality.
-/

theorem log_weight {x y z : ℝ} {r : ℕ} (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (hab : a+b=1) (hx : 0 < x) (hy : 0 < y)
    (h : ((a^r*x)^(r:ℝ)⁻¹ + (b^r*y)^(r:ℝ)⁻¹)^r ≤ z) :
    a*Real.log x + b*Real.log y ≤ Real.log z := by
  rw [Real.mul_rpow (by positivity) hx.le,Real.mul_rpow (by positivity) hy.le,
    Real.pow_rpow_inv_natCast ha.le hr.ne', Real.pow_rpow_inv_natCast hb.le hr.ne'] at h
  have hg := Real.geom_mean_le_arith_mean2_weighted ha.le hb.le
    (Real.rpow_nonneg hx.le (r:ℝ)⁻¹) (Real.rpow_nonneg hy.le (r:ℝ)⁻¹) hab
  have he := (pow_le_pow_left₀ (by positivity) hg r).trans h
  rw [mul_pow,← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul_natCast (by positivity),
    mul_comm a (r:ℝ),mul_comm b (r:ℝ),Real.rpow_natCast_mul (by positivity),
    Real.rpow_natCast_mul (by positivity),Real.rpow_inv_natCast_pow hx.le hr.ne',
    Real.rpow_inv_natCast_pow hy.le hr.ne'] at he
  have ht := Real.log_le_log (by positivity) he
  rwa [Real.log_mul (by positivity) (by positivity),Real.log_rpow hx,Real.log_rpow hy] at ht

variable {K L : ConvexBody (E j)} {W : Measure (U j)} [IsFiniteMeasure W]

theorem surface_log (hj : 2 ≤ j)
    (hk : (interior (K : Set (E j))).Nonempty) (hl : (interior (L : Set (E j))).Nonempty)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b=1)
    (hx : surface K ≪ W) (hy : surface L ≪ W) (hz : surface (a • K + b • L) ≪ W) :
    ∀ᵐ u ∂W, 0 < dens (surface K) W u → 0 < dens (surface L) W u →
      a*Real.log (dens (surface K) W u) + b*Real.log (dens (surface L) W u) ≤
        Real.log (dens (surface (a • K + b • L)) W u) := by
  have hi {t : ℝ} (ht : 0 < t) {P : ConvexBody (E j)}
      (hp : (interior (P : Set (E j))).Nonempty) :
      (interior (↑(t • P) : Set (E j))).Nonempty := by
    rw [coe_smul,interior_smul₀ ht.ne']
    exact hp.image _
  have he : surface (a • K) = ENNReal.ofReal (a^(j-1)) • surface K :=
    Cut.areaMeasure_smul (by omega) _ ha
  have hf : surface (b • L) = ENNReal.ofReal (b^(j-1)) • surface L :=
    Cut.areaMeasure_smul (by omega) _ hb
  have hr : 0 < j-1 := by omega
  have hd := surface_root' hr (by omega : j-1+1 = j) (hi ha hk) (hi hb hl)
    (he.symm ▸ hx.smul_left _) (hf.symm ▸ hy.smul_left _) hz
  rw [he,hf] at hd
  filter_upwards [hd,dens_smul (surface K) W (pow_nonneg ha.le (j-1)),
    dens_smul (surface L) W (pow_nonneg hb.le (j-1))] with u hu hv hw hx' hy'
  rw [hv,hw] at hu
  exact log_weight hr ha hb hab hx' hy' hu

end Dar.Boundary.Chart
