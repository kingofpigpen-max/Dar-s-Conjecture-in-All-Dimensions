module

public import Dar.Products
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

/-!
# Differentiation at a minimizing pair

The variation supplies nearby competitors and differentiable majorants
for the two volumes in the numerator. Stationarity is a conclusion.
Approximation by continuous tests is allowed for the atoms of a facet.
-/

open MeasureTheory Filter Topology Set
open scoped Pointwise

namespace Dar

/-- A variation of the first body of volume A, keeping the other volume B
fixed. One can also use this definition with the roles reversed.
The function m bounds the volume of the maximum intersection, not its
nth root. All three functions agree with the original volumes at zero. -/
def Perturbation (n : ℕ) (A B S X T u : ℝ) : Prop :=
  ∃ a s m : ℝ → ℝ, a 0 = A ∧ s 0 = S ∧ m 0 = 1 ∧
    HasDerivAt a X 0 ∧ HasDerivAt s T 0 ∧ HasDerivAt m u 0 ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ Q : Bodies n, Q.volumes.prodVol = a t * B ∧
      Q.volumes.sumVol ≤ s t ∧ Q.M ≤ m t

/-- Approximating the test function by continuous functions, as needed
for a singleton direction in the facet calculation. -/
def TestLimit (n : ℕ) (A B S X T u : ℝ) : Prop :=
  ∃ x d v : ℕ → ℝ, Tendsto x atTop (𝓝 X) ∧ Tendsto d atTop (𝓝 T) ∧
    Tendsto v atTop (𝓝 u) ∧ ∀ i, Perturbation n A B S (x i) (d i) (v i)

theorem Perturbation.testLimit {n : ℕ} {A B S X T u : ℝ} (h : Perturbation n A B S X T u) :
    TestLimit n A B S X T u :=
  ⟨_, _, _, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, fun _ => h⟩

namespace Geometry

variable {n : ℕ} (G : Geometry) {w : ℝ} {P : Bodies n} {A B X T u : ℝ}

theorem stationary (hn : 1 ≤ n) (hw : 1 / 2 < w) (hw' : w < 1)
    (hp : (G.data w).Minimizer w n P) (hA : 0 < A) (hB : 0 < B)
    (hprod : P.volumes.prodVol = A * B)
    (variation : Perturbation n A B P.volumes.sumVol X T u) :
    X / (A / w) - (2 * w - 1) * u = T / P.volumes.sumVol := by
  obtain ⟨a, s, m, ha, hs, hm, hax, hst, hmu, hq⟩ := variation
  have hw₀ : 0 < w := by linarith
  have hd : 0 < 2 * w - 1 := by linarith
  have hc : 0 < (w ^ w * (1 - w) ^ (1 - w)) ^ n :=
    pow_pos (mul_pos (Real.rpow_pos_of_pos hw₀ _)
      (Real.rpow_pos_of_pos (sub_pos.mpr hw') _)) _
  have ha₀ : 0 < a 0 := ha.symm ▸ hA
  have hs₀ : 0 < s 0 := hs.symm ▸ P.volumes.sum_pos
  have hm₀ : 0 < m 0 := by rw [hm]; exact zero_lt_one
  have hlocal : IsLocalMin (fun t => Real.log (s t) + (2*w-1) * Real.log (m t)
      - w * Real.log (a t)) 0 := by
    filter_upwards [hq, continuousAt_const.eventually_lt hax.continuousAt ha₀] with t ht hat
    obtain ⟨Q, hV, hS, hM⟩ := ht
    have hmt := Q.posM.trans_le hM
    have hst' := Q.volumes.sum_pos.trans_le hS
    have hmin := (G.best hw hw' (G.products w hw hw')).lower n hn Q
    rw [hp.attained] at hmin
    change P.volumes.quotient w n ≤ Q.volumes.quotient w n at hmin
    have hP : P.volumes.maxVol = 1 := hp.normalized
    unfold DarVolumes.quotient at hmin
    rw [hprod, hV, hP, Real.one_rpow, mul_one, mul_assoc] at hmin
    have hpow := Real.rpow_le_rpow Q.posM.le hM hd.le
    have h := hmin.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul hS hpow (Real.rpow_pos_of_pos Q.posM _).le
        hst'.le) hc.le) (Real.rpow_pos_of_pos (mul_pos hat hB) _).le)
    rw [mul_div_assoc, mul_div_assoc] at h
    have h' := Real.log_le_log (div_pos P.volumes.sum_pos
      (Real.rpow_pos_of_pos (mul_pos hA hB) w)) (le_of_mul_le_mul_left h hc)
    rw [Real.log_div P.volumes.sum_pos.ne' (Real.rpow_pos_of_pos (mul_pos hA hB) w).ne',
      Real.log_div (mul_pos hst' (Real.rpow_pos_of_pos hmt _)).ne'
        (Real.rpow_pos_of_pos (mul_pos hat hB) w).ne',
      Real.log_mul hst'.ne' (Real.rpow_pos_of_pos hmt _).ne',
      Real.log_rpow hmt, Real.log_rpow (mul_pos hA hB), Real.log_rpow (mul_pos hat hB),
      Real.log_mul hA.ne' hB.ne', Real.log_mul hat.ne' hB.ne'] at h'
    simp only [hs, hm, Real.log_one, ha]
    linarith only [h']
  have hzero := hlocal.hasDerivAt_eq_zero
    (((hst.log hs₀.ne').add ((hmu.log hm₀.ne').const_mul (2*w-1))).sub
      ((hax.log ha₀.ne').const_mul w))
  rw [hs, hm, div_one, ha] at hzero
  rw [div_div_eq_mul_div]
  linarith only [hzero, show X * w / A = w * (X / A) by ring]

theorem stationary_limit (hn : 1 ≤ n) (hw : 1 / 2 < w) (hw' : w < 1)
    (hp : (G.data w).Minimizer w n P) (hA : 0 < A) (hB : 0 < B)
    (hprod : P.volumes.prodVol = A * B)
    (variation : TestLimit n A B P.volumes.sumVol X T u) :
    X / (A / w) - (2 * w - 1) * u = T / P.volumes.sumVol := by
  obtain ⟨x, d, v, hx, hT, hu, h⟩ := variation
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hx.div_const (A/w)).sub (hu.const_mul (2*w-1))) (hT.div_const P.volumes.sumVol)
    (Eventually.of_forall fun i => G.stationary hn hw hw' hp hA hB hprod (h i))

end Geometry

end Dar
