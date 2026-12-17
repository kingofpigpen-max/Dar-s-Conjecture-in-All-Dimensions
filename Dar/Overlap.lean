module

public import Dar.Stability
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Group.Measure

@[expose] public section

/-!
# Translates, overlap and the quantitative Brunn–Minkowski inequality

We work with actual sets, using a translation-invariant measure. The bodies
are represented by unit-volume sets X,Y and their positive dilates aX,bY.
Existence of an optimal translate, Dar's estimate at that translate, and
the indicated instance of Brunn–Minkowski are explicit hypotheses.
-/

open MeasureTheory Set
open scoped symmDiff Pointwise ENNReal

namespace Dar

variable {E : Type*} [AddCommGroup E] [MeasurableSpace E]
  [MeasurableAdd E] {μ : Measure E} [μ.IsAddLeftInvariant]

/-- Translation by z, written as the image of the addition map. -/
def shift (z : E) (Y : Set E) : Set E := (fun y => z + y) '' Y

/-- The full symmetric difference of two translates of unit-volume sets. -/
theorem symmetric_difference {X Y : Set E} (hX : MeasurableSet X)
    (hY : MeasurableSet Y) (vx : μ X = 1) (vy : μ Y = 1) (z : E) :
    μ.real (X ∆ shift z Y) = 2 * (1 - μ.real (X ∩ shift z Y)) := by
  have hz : MeasurableSet (shift z Y) := by
    rw [shift, Set.image_add_left]
    exact hY.preimage (measurable_const_add (-z))
  have vz : μ (shift z Y) = 1 := by
    rw [shift, Set.image_add_left, measure_preimage_add, vy]
  have fx : μ X ≠ ⊤ := by simp [vx]
  have fz : μ (shift z Y) ≠ ⊤ := by simp [vz]
  have h₁ := measureReal_inter_add_sdiff hz fx
  have h₂ := measureReal_inter_add_sdiff hX fz
  rw [inter_comm] at h₂
  have rx : μ.real X = 1 := by simp [Measure.real, vx]
  have rz : μ.real (shift z Y) = 1 := by simp [Measure.real, vz]
  rw [measureReal_symmDiff_eq hX hz fx fz]
  linarith

/-- A maximum of overlap gives a minimum of symmetric difference. -/
theorem least_asymmetry {X Y : Set E} (hX : MeasurableSet X)
    (hY : MeasurableSet Y) (vx : μ X = 1) (vy : μ Y = 1) {M : ℝ}
    (hM : IsGreatest (range fun z => μ.real (X ∩ shift z Y)) M) :
    IsLeast (range fun z => μ.real (X ∆ shift z Y)) (2 * (1 - M)) := by
  constructor
  · obtain ⟨z, hz⟩ := hM.1
    exact ⟨z, (symmetric_difference hX hY vx vy z).trans (congrArg (fun x : ℝ => 2 * (1 - x)) hz)⟩
  · rintro _ ⟨z, rfl⟩
    change _ ≤ μ.real (X ∆ shift z Y)
    rw [symmetric_difference hX hY vx vy z]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (hM.2 (mem_range_self z)) _) (by norm_num)

variable [Module ℝ E]

omit [MeasurableSpace E] [MeasurableAdd E] in
/-- The set identity used to pass from equal to unequal volumes. -/
theorem split_sum {X Y : Set E} (hX : Convex ℝ X)
    {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    a • X + b • Y = (a - b) • X + b • (X + Y) := by
  rw [smul_add, ← add_assoc, ← hX.add_smul (sub_nonneg.mpr hab) hb, sub_add_cancel]

/-- Volume to the power 1/n. -/
noncomputable def radius (μ : Measure E) (n : ℕ) (X : Set E) :=
  μ.real X ^ (n : ℝ)⁻¹

/-- Corollary 1.4, with the relative asymmetry characterized by its
minimum over translations. Only the displayed instance of BM is used. -/
theorem fmp_of_dar {n : ℕ} (hn : 0 < n) {X Y : Set E}
    (hX : MeasurableSet X) (hY : MeasurableSet Y) (cx : Convex ℝ X)
    (vx : μ X = 1) (vy : μ Y = 1) {a b s : ℝ}
    (hb : 0 < b) (hab : b ≤ a) (hs : 0 < s)
    (hM : IsGreatest (range fun z => μ.real (X ∩ shift z Y)) (s ^ n))
    (dar : s + 1 / s ≤ radius μ n (X + Y))
    (bm : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      u * radius μ n X + v * radius μ n (X + Y) ≤
        radius μ n (u • X + v • (X + Y))) :
    ∃ A : ℝ, IsLeast (range fun z => μ.real (X ∆ shift z Y)) A ∧
      A ^ 2 ≤ 8 * (n : ℝ) ^ 2 * (radius μ n (a • X + b • Y) / (a + b) - 1) *
        (a ^ n / b ^ n) ^ (n : ℝ)⁻¹ := by
  have rx : μ.real X = 1 := by simp [Measure.real, vx]
  have hs₁ : s ≤ 1 := by
    apply le_of_pow_le_pow_left₀ hn.ne' (by norm_num)
    obtain ⟨z, hz⟩ := hM.1
    rw [one_pow, ← hz, ← rx]
    exact measureReal_mono inter_subset_left (by simp [vx])
  have hBM := bm (a - b) b (sub_nonneg.mpr hab) hb.le
  have hunit : radius μ n X = 1 := by simp [radius, rx]
  rw [hunit, mul_one, ← split_sum cx hb.le hab] at hBM
  exact ⟨_, least_asymmetry hX hY vx vy hM,
    stability_fmp_sq hn hs hs₁ rfl hb hab rfl dar hBM⟩

end Dar
