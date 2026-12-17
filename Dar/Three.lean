module

public import Dar.Descent
public import Dar.Weighted
public import Dar.Wulff

@[expose] public section

/-!
# The first induction step and its quantitative consequences

The plane supplies the base. In dimension three the end degrees
exhaust the range of possible reduced homology, so the first step
requires no middle-degree estimates.
-/

open MeasureTheory Set
open scoped Pointwise symmDiff

namespace Dar

theorem best_three {w : ℝ} (hw : 1/2 < w) (hw' : w < 1) :
    (model.data w).D 3 = 1 :=
  (step_of_estimates hw hw' (le_refl 2) (fun _ _ hn => by omega)).trans
    (model.best_plane hw hw')

theorem Bodies.three (P : Bodies 3) : P.Bound := by
  apply (P.bound_iff (by decide)).mpr
  intro w hw hw'
  exact (best_three hw hw').ge.trans
    ((model.best hw hw' (model.products w hw hw')).lower 3 (by decide) P)

/-- Dar's inequality, with attainment of the maximum intersection. -/
theorem three_dar_for_sets
    (K L : Set (Space 3)) (k : IsCompact K) (l : IsCompact L)
    (ck : Convex ℝ K) (cl : Convex ℝ L) (ik : (interior K).Nonempty)
    (il : (interior L).Nonempty) :
    ∃ z : Space 3, let M := volume.real (K ∩ shift z L)
                  0 < M ∧ (∀ y, volume.real (K ∩ shift y L) ≤ M) ∧
                  M ^ (3 : ℝ)⁻¹ + (volume.real K * volume.real L / M) ^ (3 : ℝ)⁻¹ ≤
                    volume.real (K + L) ^ (3 : ℝ)⁻¹ :=
  dar_sets_of_bound Bodies.three K L k l ck cl ik il

namespace Bodies

theorem three_strong_stability (P : Bodies 3) : P.StrongStability :=
  P.strong_stability (by decide) three

theorem three_weighted_stability (P : Bodies 3) {t ε : ℝ}
    (heq : volume.real P.K = volume.real P.L)
    (ht : 0 < t) (ht' : t ≤ 1/2) (he : 0 ≤ ε)
    (hvol : volume.real ((1-t) • P.K + t • P.L) ≤ (1 + ε) * volume.real P.K) :
    ∃ z : Space 3, volume.real (P.K ∆ shift z P.L) ≤
      2 * Real.sqrt 3 * Real.sqrt (ε / t) * volume.real P.K := by
  simpa only [Nat.cast_ofNat] using P.weighted_stability (by decide) three heq ht ht' he hvol

theorem three_wulff_stability (P : Bodies 3) : P.WulffStability :=
  P.wulff_stability (by decide) three

end Bodies
end Dar
