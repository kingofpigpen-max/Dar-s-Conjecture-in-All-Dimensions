module

public import Dar.Interpolation
public import Dar.PlanarBase

@[expose] public section

/-!
# The sharp two-step estimate in Corollary 1.4

Both the relative size and the asymmetry are computed from the given
bodies. Passing to unit volume transports the entire family of translated
symmetric differences. The order of the bodies is changed only in the
interpolation argument. Thus the minimizing translation always refers
to a dilate of the second body.
-/

open MeasureTheory Set
open scoped Pointwise symmDiff ENNReal

namespace Dar.Bodies

variable {n : ℕ}

/-- Corollary 1.4, with the minimum, the two successive lower bounds for
the deficit, and the Figalli–Maggi–Pratelli estimate. -/
def StrongStability (P : Bodies n) : Prop :=
  let a := radius volume n P.K
  let b := radius volume n P.L
  let β := radius volume n (P.K + P.L) / (a + b) - 1
  let σ := max (volume.real P.K / volume.real P.L) (volume.real P.L / volume.real P.K)
  ∃ A : ℝ, IsLeast (range fun z => volume.real (P.K ∆ shift z ((a / b) • P.L)) /
      volume.real P.K) A ∧
    let s := (1 - A / 2) ^ (n : ℝ)⁻¹
    (1 - s) ^ 2 / (s * (1 + σ ^ (n : ℝ)⁻¹)) ≤ β ∧
    A ^ 2 / (4 * (n : ℝ) ^ 2 * (1 + σ ^ (n : ℝ)⁻¹)) ≤
      (1 - s) ^ 2 / (s * (1 + σ ^ (n : ℝ)⁻¹)) ∧
    A ≤ 2 * Real.sqrt 2 * (n : ℝ) * Real.sqrt (β * σ ^ (n : ℝ)⁻¹)

private theorem rescaled_difference {X Y : Set (Space n)} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hX : volume.real X = 1) (z : Space n) :
    volume.real ((a • X) ∆ shift (a • z) ((a / b) • (b • Y))) / volume.real (a • X) =
      volume.real (X ∆ shift z Y) := by
  have he : shift (a • z) (a • Y) = a • shift z Y := by
    change (fun y => a • z + y) '' ((fun y => a • y) '' Y) =
      (fun y => a • y) '' ((fun y => z + y) '' Y)
    rw [image_image, image_image]
    simp only [smul_add]
  rw [smul_smul, div_mul_cancel₀ _ hb.ne', he, ← smul_set_symmDiff₀ ha.ne',
    volume_real_dilate _ ha.le, volume_real_dilate _ ha.le, hX, mul_one,
    mul_div_cancel_left₀ _ (pow_pos ha n).ne']

/-- Scaling the optimizing translation and its competitors by a bijection
preserves the least value. -/
theorem rescaled_minimum {X Y : Set (Space n)} {a b A : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hX : volume.real X = 1)
    (h : IsLeast (range fun z => volume.real (X ∆ shift z Y)) A) :
    IsLeast (range fun z => volume.real ((a • X) ∆ shift z ((a / b) • (b • Y))) /
      volume.real (a • X)) A := by
  constructor
  · obtain ⟨z, hz⟩ := h.1
    exact ⟨a • z, (rescaled_difference ha hb hX z).trans hz⟩
  · rintro _ ⟨z, rfl⟩
    have he := rescaled_difference (Y := Y) ha hb hX (a⁻¹ • z)
    rw [smul_inv_smul₀ ha.ne'] at he
    exact (h.2 (mem_range_self _)).trans_eq he.symm

private theorem ordered_interpolation (hn : 0 < n) (dar : ∀ Q : Bodies n, Q.Bound)
    (Q : Bodies n) (hX : volume.real Q.K = 1) {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) :
    a - b + b * radius volume n (Q.K + Q.L) ≤ radius volume n (a • Q.K + b • Q.L) := by
  have h := interpolate_of_dar hn dar Q (a - b) b (sub_nonneg.mpr hab) hb.le
  have hx : radius volume n Q.K = 1 := by rw [radius, hX, Real.one_rpow]
  rwa [hx, mul_one, ← split_sum Q.convexK hb.le hab] at h

private theorem symmetric_interpolation (hn : 0 < n) (dar : ∀ Q : Bodies n, Q.Bound)
    (Q : Bodies n) (hX : volume.real Q.K = 1) (hY : volume.real Q.L = 1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    max a b - min a b + min a b * radius volume n (Q.K + Q.L) ≤
      radius volume n (a • Q.K + b • Q.L) := by
  rcases le_total b a with h | h
  · rw [max_eq_left h, min_eq_right h]
    exact ordered_interpolation hn dar Q hX hb h
  · rw [max_eq_right h, min_eq_left h, add_comm Q.K, add_comm (a • Q.K)]
    let Q' := ofSets Q.L Q.K Q.compactL Q.compactK Q.convexL Q.convexK Q.intL Q.intK
    exact ordered_interpolation hn dar Q' hY ha h

private theorem size_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    max (a ^ n / b ^ n) (b ^ n / a ^ n) = max a b ^ n / min a b ^ n := by
  rcases le_total b a with h | h
  · have hp := pow_le_pow_left₀ hb.le h n
    rw [max_eq_left h, min_eq_right h,
      max_eq_left (div_le_div₀ (pow_pos ha n).le hp (pow_pos hb n) hp)]
  · have hp := pow_le_pow_left₀ ha.le h n
    rw [max_eq_right h, min_eq_left h,
      max_eq_right (div_le_div₀ (pow_pos hb n).le hp (pow_pos ha n) hp)]

/-- Dar's inequality in the given dimension implies both sharp bounds
for every pair of bodies in that dimension. -/
theorem strong_stability (P : Bodies n) (hn : 0 < n) (dar : ∀ Q : Bodies n, Q.Bound) :
    P.StrongStability := by
  let a := radius volume n P.K
  let b := radius volume n P.L
  have hK := P.posM.trans_le P.max_le.1
  have hL := P.posM.trans_le P.max_le.2
  have ha : 0 < a := Real.rpow_pos_of_pos hK _
  have hb : 0 < b := Real.rpow_pos_of_pos hL _
  have haN : a ^ n = volume.real P.K := Real.rpow_inv_natCast_pow hK.le hn.ne'
  have hbN : b ^ n = volume.real P.L := Real.rpow_inv_natCast_pow hL.le hn.ne'
  have hiK : (interior (a⁻¹ • P.K)).Nonempty := by
    rw [interior_smul₀ (inv_pos.mpr ha).ne']
    exact P.intK.smul_set
  have hiL : (interior (b⁻¹ • P.L)).Nonempty := by
    rw [interior_smul₀ (inv_pos.mpr hb).ne']
    exact P.intL.smul_set
  let Q := ofSets _ _ (P.compactK.smul a⁻¹) (P.compactL.smul b⁻¹)
    (P.convexK.smul a⁻¹) (P.convexL.smul b⁻¹) hiK hiL
  have hX : volume.real Q.K = 1 := by
    change volume.real (a⁻¹ • P.K) = 1
    rw [volume_real_dilate _ (inv_pos.mpr ha).le, inv_pow, haN, inv_mul_cancel₀ hK.ne']
  have hY : volume.real Q.L = 1 := by
    change volume.real (b⁻¹ • P.L) = 1
    rw [volume_real_dilate _ (inv_pos.mpr hb).le, inv_pow, hbN, inv_mul_cancel₀ hL.ne']
  have hax : a • Q.K = P.K := smul_inv_smul₀ ha.ne' P.K
  have hby : b • Q.L = P.L := smul_inv_smul₀ hb.ne' P.L
  let A := 2 * (1 - Q.M)
  have hmin := least_asymmetry Q.compactK.measurableSet Q.compactL.measurableSet
    ((ENNReal.toReal_eq_one_iff _).mp hX) ((ENNReal.toReal_eq_one_iff _).mp hY) Q.maximum
  have hmin' := rescaled_minimum ha hb hX hmin
  rw [hax, hby] at hmin'
  refine ⟨A, hmin', ?_⟩
  let s := Q.M ^ (n : ℝ)⁻¹
  have hs : 0 < s := Real.rpow_pos_of_pos Q.posM _
  have hs₁ : s ≤ 1 := Real.rpow_le_one Q.posM.le (Q.max_le.1.trans_eq hX) (by positivity)
  have hA : A = 2 * (1 - s ^ n) := by
    rw [show s ^ n = Q.M from Real.rpow_inv_natCast_pow Q.posM.le hn.ne']
  have hD : s + 1 / s ≤ radius volume n (Q.K + Q.L) := by
    have h := dar Q
    rw [Bound, hX, hY, one_mul, Real.one_rpow] at h
    exact h
  have hBM := symmetric_interpolation hn dar Q hX hY ha hb
  rw [hax, hby] at hBM
  let σ := max (volume.real P.K / volume.real P.L) (volume.real P.L / volume.real P.K)
  have hσ : σ = max a b ^ n / min a b ^ n := by
    unfold σ
    rw [← haN, ← hbN, size_ratio ha hb]
  have he := stability hn hs hs₁ hA (lt_min ha hb) min_le_max hσ hD hBM
  have hf := stability_fmp hn hs hs₁ hA (lt_min ha hb) min_le_max hσ hD hBM
  rw [max_add_min] at he hf
  have hsA : (1 - A / 2) ^ (n : ℝ)⁻¹ = s := by
    rw [show 1 - A / 2 = Q.M by unfold A; ring]
  dsimp only
  rw [hsA]
  exact ⟨he.1, he.2, hf⟩

/-- The planar case has no geometric hypotheses beyond the two bodies. -/
theorem planar_strong_stability (P : Bodies 2) : P.StrongStability :=
  P.strong_stability (by decide) planar

end Dar.Bodies
