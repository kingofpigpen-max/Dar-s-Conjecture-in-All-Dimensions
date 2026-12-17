module

public import Dar.Dilation
public import Dar.Radii

@[expose] public section

/-!
# The planar theorem from two classical mixed-area facts

The radii and the containment alternatives are derived for the actual
compact convex sets. The mixed area is read off at weight one.
-/

open MeasureTheory Set
open scoped Pointwise

namespace Dar

namespace Bodies

variable (P : Bodies 2)

/-- Twice the mixed area, defined through the sum. -/
noncomputable def crossArea : ℝ :=
  volume.real (P.K + P.L) - volume.real P.K - volume.real P.L

def AreaPolynomial : Prop :=
  ∀ t : ℝ, 0 < t → volume.real (P.K + t • P.L) =
    volume.real P.K + t * P.crossArea + t ^ 2 * volume.real P.L

/-- Relative Bonnesen with the extremal inclusion radii. -/
def RelativeBonnesen : Prop :=
  ∀ r R : ℝ, IsGreatest {s | P.Inscribed s} r →
    IsLeast {s | P.Circumscribed s} R →
    ∀ t : ℝ, r ≤ t → t ≤ R → volume.real P.K / t + t * volume.real P.L ≤ P.crossArea

theorem radii_le {r R : ℝ} (hi : P.Inscribed r) (ho : P.Circumscribed R) : r ≤ R := by
  obtain ⟨hr, x, hx⟩ := hi
  obtain ⟨hR, y, hy⟩ := ho
  have hf : volume (shift y (R • P.L)) ≠ ⊤ := by
    rw [shift, image_add_left, measure_preimage_add]
    exact (P.compactL.smul R).measure_lt_top.ne
  have he (a : Space 2) (U : Set (Space 2)) : volume.real (shift a U) = volume.real U := by
    rw [Measure.real, shift, image_add_left, measure_preimage_add]; rfl
  have hv := measureReal_mono (hx.trans hy) hf
  rw [he, he, volume_real_dilate _ hr.le, volume_real_dilate _ hR.le] at hv
  exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hR.le
    (le_of_mul_le_mul_right hv (P.posM.trans_le P.max_le.2))

theorem planar_bm (hb : P.RelativeBonnesen) :
    volume.real P.K ^ ((2 : ℝ)⁻¹) + volume.real P.L ^ ((2 : ℝ)⁻¹) ≤
      volume.real (P.K + P.L) ^ ((2 : ℝ)⁻¹) := by
  obtain ⟨r, hr⟩ := P.exists_isGreatest_inscribed (by decide)
  obtain ⟨R, hR⟩ := P.exists_isLeast_circumscribed (by decide)
  have h := hb r R hr hR r le_rfl (P.radii_le hr.1 hR.1)
  have hr₀ : 0 < r := hr.1.1
  have ha := Real.sq_sqrt (P.posM.trans_le P.max_le.1).le
  have hc := Real.sq_sqrt (P.posM.trans_le P.max_le.2).le
  rw [← one_div (2 : ℝ), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  apply Real.le_sqrt_of_sq_le
  have h₁ := mul_le_mul_of_nonneg_right h hr₀.le
  rw [add_mul, div_mul_cancel₀ _ hr₀.ne', crossArea] at h₁
  apply le_of_mul_le_mul_right _ hr₀
  linarith only [h₁, sq_nonneg (√(volume.real P.K) - r * √(volume.real P.L)),
    congrArg (fun x => x * r ^ 2) hc, ha, congrArg (· * r) ha, congrArg (· * r) hc]

/-- Xi–Leng's planar bound for the actual sets, conditional only on the
area expansion and the relative Bonnesen inequality. -/
theorem planar_of_bonnesen (hp : P.AreaPolynomial) (hb : P.RelativeBonnesen) : P.Bound := by
  obtain ⟨r, hr⟩ := P.exists_isGreatest_inscribed (by decide)
  obtain ⟨R, hR⟩ := P.exists_isLeast_circumscribed (by decide)
  apply plane_of_data
  rcases lt_or_ge r 1 with h | h
  · rcases lt_or_ge 1 R with h' | h'
    · obtain ⟨x, hx⟩ := hr.1.2
      obtain ⟨y, hy⟩ := hR.1.2
      refine Or.inr ⟨r, R, P.crossArea / 2, x, y, hr.1.1, h, h', hx, hy, ?_, ?_⟩
      · intro t ht
        rw [hp t ht]
        ring
      · intro s hs hs'
        linarith only [hb r R hr hR s hs hs']
    · exact Or.inl ⟨P.max_eq_min_of_circumscribed hR.1 h', P.planar_bm hb⟩
  · exact Or.inl ⟨P.max_eq_min_of_inscribed hr.1 h, P.planar_bm hb⟩

end Bodies

end Dar
