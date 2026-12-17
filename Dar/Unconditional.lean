module

public import Dar.Intervals
public import Dar.Weighted
public import Dar.SetPerimeter

@[expose] public section

/-!
# Dar's inequality and its quantitative consequences for convex sets

The local comparison of forms enters only through `Remaining`. The
proof of `Remaining.bound` inducts at each fixed weight from the
planar theorem. In dimension one the separate interval calculation
applies. Every translation and symmetric difference below is taken
in the original coordinates of the two sets.
-/

open Set MeasureTheory
open scoped Pointwise symmDiff

namespace Dar.Remaining

variable (h : Remaining) {n : ℕ}
include h

/-- The best constant at a fixed weight in all positive dimensions. -/
theorem best_constant {w : ℝ} (hw : 1/2 < w) (hw' : w < 1) (hn : 1 ≤ n) :
    (model.data w).D n = 1 := by
  have hp := model.products w hw hw'
  have hb := model.best hw hw' hp
  exact le_antisymm ((model.data w).best_le_one hw hw' hb hp hn)
    (hb.greatest n hn 1 fun P => (P.bound_iff hn).mp (all_dimensions h hn P) w hw hw')

/-- Dar's inequality with an attaining translate of the second set. -/
theorem dar_for_sets (hn : 1 ≤ n) (K L : Set (Space n))
    (k : IsCompact K) (l : IsCompact L) (ck : Convex ℝ K) (cl : Convex ℝ L)
    (ik : (interior K).Nonempty) (il : (interior L).Nonempty) :
    ∃ z : Space n, let M := volume.real (K ∩ shift z L)
                  0 < M ∧ (∀ y, volume.real (K ∩ shift y L) ≤ M) ∧
                  M ^ (n : ℝ)⁻¹ + (volume.real K * volume.real L / M) ^ (n : ℝ)⁻¹ ≤
                    volume.real (K + L) ^ (n : ℝ)⁻¹ :=
  dar_sets_of_bound (all_dimensions h hn) K L k l ck cl ik il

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
  stability_conditional h hn (Bodies.ofSets K L k l ck cl ik il)

/-- The weighted estimate for equal volumes, with an explicit translate. -/
theorem weighted_for_sets (hn : 2 ≤ n) (K L : Set (Space n))
    (k : IsCompact K) (l : IsCompact L) (ck : Convex ℝ K) (cl : Convex ℝ L)
    (ik : (interior K).Nonempty) (il : (interior L).Nonempty)
    {t ε : ℝ} (heq : volume.real K = volume.real L) (ht : 0 < t)
    (ht' : t ≤ 1/2) (he : 0 ≤ ε)
    (hvol : volume.real ((1-t) • K + t • L) ≤ (1 + ε) * volume.real K) :
    ∃ z : Space n, volume.real (K ∆ shift z L) ≤
      2 * Real.sqrt n * Real.sqrt (ε / t) * volume.real K :=
  (Bodies.ofSets K L k l ck cl ik il).weighted_stability
    (by omega) (h.bound hn) heq ht ht' he hvol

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
        A ^ 2 / (4 * (n : ℝ) ^ 2 * c) ≤ (1 - s) ^ 2 / (s * c) := by
  let P := Bodies.ofSets K L k l ck cl ik il
  have ha : 0 < radius volume n P.K := Real.rpow_pos_of_pos (P.posM.trans_le P.max_le.1) _
  have hb : 0 < radius volume n P.L := Real.rpow_pos_of_pos (P.posM.trans_le P.max_le.2) _
  have hw := P.wulff_stability hn (h.bound hn)
  unfold Bodies.WulffStability at hw
  dsimp only at hw
  rw [← P.normalized_perimeter (by omega) ha hb] at hw
  exact hw

end Dar.Remaining
