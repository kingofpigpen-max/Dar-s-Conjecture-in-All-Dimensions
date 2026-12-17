module

public import Dar.Stationarity
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal

@[expose] public section

/-!
# Pointwise Euler–Lagrange identities

Nonnegative continuous tests determine finite measures on the sphere.
The two identities therefore hold as measure equalities. We take their
Radon–Nikodym derivatives with respect to the sum of the four surface
area measures. This sum also dominates both contact measures.
-/

open Convex MeasureTheory Set
open scoped Pointwise NNReal ENNReal

namespace Dar.Competitor

variable {n : ℕ} {P : Bodies n} {K L C : ConvexBody (E n)}
variable {μ ν : Measure (U n)} {w : ℝ}

private theorem real_add (A B W : Measure (U n)) [IsFiniteMeasure A]
    [IsFiniteMeasure B] [IsFiniteMeasure W] :
    ∀ᵐ u ∂W, ((A+B).rnDeriv W u).toReal =
      (A.rnDeriv W u).toReal + (B.rnDeriv W u).toReal := by
  filter_upwards [Measure.rnDeriv_add' A B W, Measure.rnDeriv_lt_top A W,
    Measure.rnDeriv_lt_top B W] with u hu ha hb
  rw [hu, Pi.add_apply, ENNReal.toReal_add ha.ne hb.ne]

private theorem real_smul (A W : Measure (U n)) [IsFiniteMeasure A]
    [IsFiniteMeasure W] (c : ℝ≥0) :
    ∀ᵐ u ∂W, ((c • A).rnDeriv W u).toReal = c * (A.rnDeriv W u).toReal := by
  filter_upwards [Measure.rnDeriv_smul_left' A W c] with u hu
  rw [hu, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]

/-- Pass from a variational identity for all tests to its density form. -/
private theorem density_of_tests (A B T W : Measure (U n)) [IsFiniteMeasure A]
    [IsFiniteMeasure B] [IsFiniteMeasure T] [IsFiniteMeasure W]
    {a d s : ℝ} (ha : 0 < a) (hd : 0 < d) (hs : 0 < s)
    (h : ∀ f : U n → ℝ, Test f →
      (∫ u, f u ∂A) / a - d * (∫ u, f u ∂B) = (∫ u, f u ∂T) / s) :
    ∀ᵐ u ∂W, (A.rnDeriv W u).toReal / a - d * (B.rnDeriv W u).toReal =
      (T.rnDeriv W u).toReal / s := by
  let x : ℝ≥0 := ⟨a⁻¹, (inv_pos.mpr ha).le⟩
  let y : ℝ≥0 := ⟨d, hd.le⟩
  let z : ℝ≥0 := ⟨s⁻¹, (inv_pos.mpr hs).le⟩
  have he : x • A = y • B + z • T := by
    apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
    intro f
    have hf : Test (fun u => (f u : ℝ)) :=
      .continuous (NNReal.continuous_coe.comp f.continuous) (fun u => (f u).property)
    rw [integral_add_measure (hf.integrable _) (hf.integrable _),
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_smul_nnreal_measure]
    change a⁻¹ * (∫ u, (f u : ℝ) ∂A) =
      d * (∫ u, (f u : ℝ) ∂B) + s⁻¹ * (∫ u, (f u : ℝ) ∂T)
    simpa only [div_eq_inv_mul, sub_eq_iff_eq_add', add_comm] using h _ hf
  filter_upwards [real_smul A W x, real_smul B W y, real_smul T W z,
    real_add (y • B) (z • T) W] with u hx hy hz hu
  rw [he, hu, hy, hz] at hx
  rw [div_eq_inv_mul, div_eq_inv_mul, sub_eq_iff_eq_add']
  exact hx.symm

/-- If the sum has positive density wherever one summand does, then all
three densities are positive wherever the intersection has positive density. -/
private theorem positive_densities {X Y T H m p a b d s : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hs : 0 < s)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (ht : 0 ≤ T) (hm : 0 ≤ m) (hp : 0 ≤ p)
    (e₁ : X / a - d*m = T / s) (e₂ : Y / b - d*p = T / s) (e₃ : H = m+p)
    (h : 0 < X+Y → 0 < T) (hH : 0 < H) : 0 < X ∧ 0 < Y ∧ 0 < T := by
  have hT : 0 < T := by
    apply h
    by_contra! hxy
    rw [show X = 0 by linarith, zero_div] at e₁
    rw [show Y = 0 by linarith, zero_div] at e₂
    rw [e₃] at hH
    linarith only [e₁, e₂, mul_pos hd hH, div_nonneg ht hs.le]
  exact ⟨(div_pos_iff_of_pos_right ha).mp (by
           linarith only [e₁, mul_nonneg hd.le hm, div_pos hT hs]),
         (div_pos_iff_of_pos_right hb).mp (by
           linarith only [e₂, mul_nonneg hd.le hp, div_pos hT hs]), hT⟩

/-- Simultaneous density identities with respect to one finite reference
measure. The final implication can be applied using the surface area
density inequality for the sum. -/
theorem Position.euler_densities (pos : Position P K L C) (hn : 0 < n)
    (G : Geometry) (hw : 1/2 < w) (hw' : w < 1) (hp : (G.data w).Minimizer w n P)
    (hc : Contacts K L C μ ν) (hc' : Contacts L K C ν μ) :
    ∃ W : Measure (U n), IsFiniteMeasure W ∧ area K ≪ W ∧ area L ≪ W ∧
      area (K+L) ≪ W ∧ area C ≪ W ∧ μ ≪ W ∧ ν ≪ W ∧
      ∀ᵐ u ∂W,
        let X := ((area K).rnDeriv W u).toReal
        let Y := ((area L).rnDeriv W u).toReal
        let T := ((area (K+L)).rnDeriv W u).toReal
        let H := ((area C).rnDeriv W u).toReal
        let m := (μ.rnDeriv W u).toReal
        let p := (ν.rnDeriv W u).toReal
        X / (volume.real P.K / w) - (2*w-1)*m = T / P.volumes.sumVol ∧
        Y / (volume.real P.L / w) - (2*w-1)*p = T / P.volumes.sumVol ∧
        H = m+p ∧ ((0 < X+Y → 0 < T) → 0 < H → 0 < X ∧ 0 < Y ∧ 0 < T) := by
  have := hc.finite
  have := hc'.finite
  have : IsFiniteMeasure (area K) := isFiniteMeasure_lpSurfaceAreaMeasure 1 K
  have : IsFiniteMeasure (area L) := isFiniteMeasure_lpSurfaceAreaMeasure 1 L
  have : IsFiniteMeasure (area (K+L)) := isFiniteMeasure_lpSurfaceAreaMeasure 1 (K+L)
  have : IsFiniteMeasure (area C) := isFiniteMeasure_lpSurfaceAreaMeasure 1 C
  let W := (area K + area L) + (area (K+L) + area C)
  have : IsFiniteMeasure W := by unfold W; infer_instance
  have hab : area K + area L ≤ W := Measure.le_add_right le_rfl
  have htc : area (K+L) + area C ≤ W := Measure.le_add_left le_rfl
  have hC : area C ≤ W := (Measure.le_add_left le_rfl).trans htc
  have hmn : μ + ν ≤ W := hc.split.symm.le.trans hC
  refine ⟨W, inferInstance, Measure.absolutelyContinuous_of_le ((Measure.le_add_right le_rfl).trans hab),
    Measure.absolutelyContinuous_of_le ((Measure.le_add_left le_rfl).trans hab),
    Measure.absolutelyContinuous_of_le ((Measure.le_add_right le_rfl).trans htc),
    Measure.absolutelyContinuous_of_le hC,
    Measure.absolutelyContinuous_of_le ((Measure.le_add_right le_rfl).trans hmn),
    Measure.absolutelyContinuous_of_le ((Measure.le_add_left le_rfl).trans hmn), ?_⟩
  have hwp : 0 < w := by linarith
  have ha := div_pos (P.posM.trans_le P.max_le.1) hwp
  have hb := div_pos (P.posM.trans_le P.max_le.2) hwp
  have hd : 0 < 2*w-1 := by linarith
  have hs := P.volumes.sum_pos
  have h₁ := density_of_tests (area K) μ (area (K+L)) W ha hd hs
    (fun _ hf => (pos.euler_lagrange hn G hw hw' hp hc hc' hf).1)
  have h₂ := density_of_tests (area L) ν (area (K+L)) W hb hd hs
    (fun _ hf => (pos.euler_lagrange hn G hw hw' hp hc hc' hf).2)
  filter_upwards [h₁, h₂, real_add μ ν W] with u hu hv hq
  rw [← hc.split] at hq
  exact ⟨hu, hv, hq, positive_densities ha hb hd hs ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hu hv hq⟩

end Dar.Competitor
