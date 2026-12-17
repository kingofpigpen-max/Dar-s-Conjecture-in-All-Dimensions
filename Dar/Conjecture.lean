module

public import Dar.ApproximationReduction
public import Dar.FieldRegularity
public import Dar.GibbsPullback
public import Dar.Unconditional

@[expose] public section

/-!
# Dar's conjecture

The two estimates on parallel bodies give the local comparison of
energies. This supplies the last input to the dimensional induction.
The results below are stated directly for subsets of Euclidean space.
-/

open Set MeasureTheory
open scoped Pointwise symmDiff

namespace Dar
open Boundary Competitor

/-- Both approximation estimates used in the induction step. -/
theorem approximation_limits {n : ℕ} [NeZero n]
    [Fact (Module.finrank ℝ (E n) = n-1+1)] (hn : 2 ≤ n) :
    Smoothing.Limits n := by
  constructor
  · intro Z X t ht he hi
    subst Z
    exact Smoothing.lower_stable_of_round hn ht hi
  · intro C r hi hr
    exact Smoothing.pullbackApproximation hn
      (interior_mono (parallel_subset C r) hi) hr rfl

/-- Local comparison of energies for all dimensions needed above three. -/
theorem local_energy_comparison : Remaining :=
  Remaining.of_limits fun hn => approximation_limits (by omega)

/-- Induction from the planar inequality, with the interval case added. -/
theorem dar {n : ℕ} (hn : 1 ≤ n) (P : Bodies n) : P.Bound :=
  all_dimensions local_energy_comparison hn P

variable {n : ℕ}

/-- The best constant at a fixed weight in all positive dimensions. -/
theorem best_constant {w : ℝ} (hw : 1/2 < w) (hw' : w < 1) (hn : 1 ≤ n) :
    (model.data w).D n = 1 :=
  local_energy_comparison.best_constant hw hw' hn

/-- Dar's inequality with an attaining translate of the second set. -/
theorem dar_for_sets (hn : 1 ≤ n) (K L : Set (Space n))
    (k : IsCompact K) (l : IsCompact L) (ck : Convex ℝ K) (cl : Convex ℝ L)
    (ik : (interior K).Nonempty) (il : (interior L).Nonempty) :
    ∃ z : Space n, let M := volume.real (K ∩ shift z L)
                  0 < M ∧ (∀ y, volume.real (K ∩ shift y L) ≤ M) ∧
                  M ^ (n : ℝ)⁻¹ + (volume.real K * volume.real L / M) ^ (n : ℝ)⁻¹ ≤
                    volume.real (K + L) ^ (n : ℝ)⁻¹ :=
  local_energy_comparison.dar_for_sets hn K L k l ck cl ik il

/-- The two lower bounds for the Brunn–Minkowski deficit and the
Figalli–Maggi–Pratelli estimate at the same minimum asymmetry. -/
theorem fmp_for_sets (hn : 2 ≤ n) (K L : Set (Space n))
    (k : IsCompact K) (l : IsCompact L) (ck : Convex ℝ K) (cl : Convex ℝ L)
    (ik : (interior K).Nonempty) (il : (interior L).Nonempty) :
    let a := radius volume n K
    let b := radius volume n L
    let β := radius volume n (K + L) / (a + b) - 1
    let σ := max (volume.real K / volume.real L) (volume.real L / volume.real K)
    ∃ A : ℝ, IsLeast (range fun z => volume.real (K ∆ shift z ((a / b) • L)) /
        volume.real K) A ∧
      let s := (1 - A / 2) ^ (n : ℝ)⁻¹
      (1 - s) ^ 2 / (s * (1 + σ ^ (n : ℝ)⁻¹)) ≤ β ∧
      A ^ 2 / (4 * (n : ℝ) ^ 2 * (1 + σ ^ (n : ℝ)⁻¹)) ≤
        (1 - s) ^ 2 / (s * (1 + σ ^ (n : ℝ)⁻¹)) ∧
      A ≤ 2 * Real.sqrt 2 * (n : ℝ) * Real.sqrt (β * σ ^ (n : ℝ)⁻¹) :=
  local_energy_comparison.fmp_for_sets hn K L k l ck cl ik il

/-- The weighted estimate for equal volumes, with an explicit translate. -/
theorem weighted_for_sets (hn : 2 ≤ n) (K L : Set (Space n))
    (k : IsCompact K) (l : IsCompact L) (ck : Convex ℝ K) (cl : Convex ℝ L)
    (ik : (interior K).Nonempty) (il : (interior L).Nonempty)
    {t ε : ℝ} (heq : volume.real K = volume.real L) (ht : 0 < t)
    (ht' : t ≤ 1/2) (he : 0 ≤ ε)
    (hvol : volume.real ((1-t) • K + t • L) ≤ (1 + ε) * volume.real K) :
    ∃ z : Space n, volume.real (K ∆ shift z L) ≤
      2 * Real.sqrt n * Real.sqrt (ε / t) * volume.real K :=
  local_energy_comparison.weighted_for_sets hn K L k l ck cl ik il heq ht ht' he hvol

/-- The quantitative Wulff estimate in terms of the right derivative
of the Minkowski volume, with the factor 1 − 2^(1−n). -/
theorem wulff_for_sets (hn : 2 ≤ n) (K L : Set (Space n))
    (k : IsCompact K) (l : IsCompact L) (ck : Convex ℝ K) (cl : Convex ℝ L)
    (ik : (interior K).Nonempty) (il : (interior L).Nonempty) :
    let a := radius volume n K
    let b := radius volume n L
    let c := 1 - 1 / (2 : ℝ) ^ (n - 1)
    ∃ A : ℝ, IsLeast (range fun z => volume.real (K ∆ shift z ((a/b) • L)) /
        volume.real K) A ∧
      let s := (1 - A/2) ^ (n : ℝ)⁻¹
      (1 - s) ^ 2 / (s * c) ≤ anisotropicPerimeter K L / ((n:ℝ)*a^(n-1)*b) - 1 ∧
        A ^ 2 / (4 * (n : ℝ) ^ 2 * c) ≤ (1 - s) ^ 2 / (s * c) :=
  local_energy_comparison.wulff_for_sets hn K L k l ck cl ik il

end Dar
