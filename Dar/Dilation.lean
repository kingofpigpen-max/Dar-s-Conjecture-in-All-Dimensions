module

public import Dar.Bodies
public import Dar.Plane
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# A direct inclusion for two independently translated dilates

This step uses no mixed volume or surface area measure. The centers of
the two containments may differ. Only in the last theorem do we use
the planar area polynomial and the relative Bonnesen bound.
-/

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace Dar

theorem volume_real_dilate {n : ℕ} (X : Set (Space n)) {c : ℝ} (hc : 0 ≤ c) :
    volume.real (c • X) = c ^ n * volume.real X := by
  rw [Measure.real, Measure.addHaar_smul_of_nonneg volume hc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hc _)]
  simp [Space, Measure.real]

namespace Bodies

variable {n : ℕ} (P : Bodies n)

/-- The smaller dilate fits in K after translation by x. The larger
dilate contains K after translation by y. -/
theorem sandwich_overlap {r R w : ℝ} {x y : Space n}
    (hr : 0 < r) (hr₁ : r < 1) (hR : 1 < R)
    (hi : shift x (r • P.L) ⊆ P.K) (ho : P.K ⊆ shift y (R • P.L))
    (hw : w = r * (R - 1) / (1 - r)) :
    volume.real (P.K + w • P.L) ≤ (R + w) ^ n * P.M := by
  have hw₀ : 0 < w := hw.symm ▸ div_pos (mul_pos hr (sub_pos.mpr hR)) (sub_pos.mpr hr₁)
  have hR₀ : 0 < R := by linarith
  have hc : 0 < R + w := by positivity
  have he : R + w = 1 + w / r := by
    rw [hw]
    have : 0 < 1 - r := by linarith
    field_simp
    ring
  let d := (w / r) • x
  let z := (R + w)⁻¹ • (d + y)
  have hz : (R + w) • z = d + y := smul_inv_smul₀ hc.ne' _
  have inclusion : shift d (P.K + w • P.L) ⊆ (R + w) • (P.K ∩ shift z P.L) := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨k, hk, q, hq, rfl⟩ := Set.mem_add.mp hp
    obtain ⟨l, hl, rfl⟩ := Set.mem_smul_set.mp hq
    have ha : d + (k + w • l) ∈ (R + w) • P.K := by
      rw [he, P.convexK.add_smul zero_le_one (div_pos hw₀ hr).le, one_smul]
      have hkl : x + r • l ∈ P.K := hi ⟨_, Set.mem_smul_set.mpr ⟨l, hl, rfl⟩, rfl⟩
      refine Set.mem_add.mpr ⟨k, hk, _, Set.mem_smul_set.mpr ⟨_, hkl, rfl⟩, ?_⟩
      rw [smul_add, smul_smul, div_mul_cancel₀ _ hr.ne']
      unfold d
      abel
    obtain ⟨v, hv, hvk⟩ := ho hk
    obtain ⟨u, hu, rfl⟩ := Set.mem_smul_set.mp hv
    have hb : R • u + w • l ∈ (R + w) • P.L := by
      rw [P.convexL.add_smul hR₀.le hw₀.le]
      exact Set.mem_add.mpr ⟨_, Set.mem_smul_set.mpr ⟨u, hu, rfl⟩, _,
        Set.mem_smul_set.mpr ⟨l, hl, rfl⟩, rfl⟩
    obtain ⟨a, ha, ea⟩ := Set.mem_smul_set.mp ha
    obtain ⟨b, hb, eb⟩ := Set.mem_smul_set.mp hb
    refine Set.mem_smul_set.mpr ⟨a, ⟨ha, b, hb, ?_⟩, ea⟩
    apply smul_right_injective (Space n) hc.ne'
    change (R + w) • (z + b) = (R + w) • a
    change y + R • u = k at hvk
    rw [smul_add, hz, eb, ea, ← hvk]
    abel
  have hf : IsCompact ((R + w) • (P.K ∩ shift z P.L)) := (P.compactK.inter_right
    (P.compactL.image (continuous_const.add continuous_id')).isClosed).smul (R + w)
  have h := measureReal_mono inclusion (hf.measure_lt_top (μ := volume)).ne
  rw [volume_real_dilate _ hc.le, shift, Measure.real, Set.image_add_left, measure_preimage_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left (P.maximum.2 (mem_range_self z)) (pow_nonneg hc.le _))

end Bodies

/-- In the noncontainment case the geometric data consist of two
containments, the two values of the mixed-area polynomial and Bonnesen.
The area of an intersection in dilation position is not an input. -/
def PlanarData (P : Bodies 2) : Prop :=
  let A := volume.real P.K
  let B := volume.real P.L
  let d := volume.real (P.K + P.L)
  (P.M = min A B ∧ A ^ ((2 : ℝ)⁻¹) + B ^ ((2 : ℝ)⁻¹) ≤ d ^ ((2 : ℝ)⁻¹)) ∨
    ∃ (r R V : ℝ) (x y : Space 2), 0 < r ∧ r < 1 ∧ 1 < R ∧
      shift x (r • P.L) ⊆ P.K ∧ P.K ⊆ shift y (R • P.L) ∧
      (∀ w : ℝ, 0 < w → volume.real (P.K + w • P.L) = A + 2 * w * V + w ^ 2 * B) ∧
      ∀ s : ℝ, r ≤ s → s ≤ R → A / s + s * B ≤ 2 * V

theorem plane_of_data (P : Bodies 2) (h : PlanarData P) : P.Bound := by
  unfold Bodies.Bound
  rw [Nat.cast_ofNat]
  rcases h with ⟨hc, hBM⟩ | ⟨r, R, V, x, y, hr, hr₁, hR, hi, ho, hp, hb⟩
  · exact planar_dar_containment P.posM hc hBM
  · let w := r * (R - 1) / (1 - r)
    have hw : 0 < w := div_pos (mul_pos hr (sub_pos.mpr hR)) (sub_pos.mpr hr₁)
    have ha := P.sandwich_overlap hr hr₁ hR hi ho (w := w) rfl
    rw [hp w hw] at ha
    have hd := hp 1 zero_lt_one
    rw [one_smul, one_pow, one_mul, mul_one, add_right_comm] at hd
    exact planar_dar hr hr₁ hR rfl P.posM le_rfl P.max_le.1 P.max_le.2 hd ha hb

end Dar
