module

public import Dar.Bodies
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# A lower bound for the maximum overlap

Write f for the convolution of the indicators of K and L. Integrating
f(y + l) over K × L gives its second moment. Interchanging the order
of integration inside that moment gives the volume of K ∩ ((x − l) + L),
which is at most M. Integrating 2 M f ≤ f² + M² 1_{K+L} now gives the
claim, without needing convexity.
-/

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace Dar.Bodies

variable {n : ℕ} (P : Bodies n)

private noncomputable def sumDensity (z : Space n) : ℝ≥0∞ :=
  ∫⁻ x in P.K, P.L.indicator (1 : Space n → ℝ≥0∞) (z - x)

private theorem sumDensity_measurable : Measurable P.sumDensity := by
  unfold sumDensity
  apply Measurable.lintegral_prod_right
  exact (measurable_one.indicator P.compactL.measurableSet).comp (measurable_fst.sub measurable_snd)

/-- Integration against the density of the addition map. -/
private theorem integrate_sumDensity {g : Space n → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, g z * P.sumDensity z) = ∫⁻ y in P.K, ∫⁻ l in P.L, g (y + l) := by
  have hi : Measurable (P.L.indicator (1 : Space n → ℝ≥0∞)) :=
    measurable_one.indicator P.compactL.measurableSet
  calc
    _ = ∫⁻ z, ∫⁻ y in P.K, g z * P.L.indicator (1 : Space n → ℝ≥0∞) (z - y) := by
      apply lintegral_congr
      intro z
      exact (lintegral_const_mul (g z) (hi.comp (measurable_const.sub measurable_id))).symm
    _ = ∫⁻ y in P.K, ∫⁻ z, g z * P.L.indicator (1 : Space n → ℝ≥0∞) (z - y) := by
      apply lintegral_lintegral_swap
      exact ((hg.comp measurable_fst).mul (hi.comp (measurable_fst.sub measurable_snd))).aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro y
      rw [← lintegral_add_left_eq_self (fun z => g z *
        P.L.indicator (1 : Space n → ℝ≥0∞) (z - y)) y,
        ← lintegral_indicator P.compactL.measurableSet]
      apply lintegral_congr
      intro l
      by_cases hl : l ∈ P.L <;> simp [hl]

private theorem sumDensity_mass :
    (∫⁻ z, P.sumDensity z) = volume P.K * volume P.L := by
  simpa only [one_mul, setLIntegral_const, mul_comm] using
    P.integrate_sumDensity (measurable_const (a := (1 : ℝ≥0∞)))

/-- In the second moment, the innermost integral is precisely an overlap. -/
private theorem translated_overlap_le (l x : Space n) :
    (∫⁻ y in P.K, P.L.indicator (1 : Space n → ℝ≥0∞) (y + l - x)) ≤
      ENNReal.ofReal P.M := by
  let Z := shift (x - l) P.L
  have hz : MeasurableSet Z := by
    rw [show Z = shift (x - l) P.L from rfl, shift, image_add_left]
    exact P.compactL.measurableSet.preimage (measurable_const_add _)
  calc
    _ = ∫⁻ y in P.K, Z.indicator (1 : Space n → ℝ≥0∞) y := by
      apply lintegral_congr
      intro y
      have hm : y ∈ Z ↔ y + l - x ∈ P.L := by
        unfold Z
        rw [shift, image_add_left, mem_preimage, show -(x - l) + y = y + l - x by abel]
      by_cases h : y ∈ Z
      · rw [indicator_of_mem h, indicator_of_mem (hm.mp h)]
        rfl
      · rw [indicator_of_notMem h, indicator_of_notMem (mt hm.mpr h)]
    _ = volume (P.K ∩ Z) := by
      rw [lintegral_indicator_one hz, Measure.restrict_apply hz, inter_comm]
    _ ≤ ENNReal.ofReal P.M := by
      have hf : volume (P.K ∩ Z) ≠ ⊤ :=
        ((measure_mono inter_subset_left).trans_lt P.compactK.measure_lt_top).ne
      exact (ENNReal.le_ofReal_iff_toReal_le hf P.posM.le).mpr (P.maximum.2 (mem_range_self (x - l)))

private theorem sumDensity_second_moment :
    (∫⁻ z, P.sumDensity z * P.sumDensity z) ≤
      ENNReal.ofReal P.M * (volume P.K * volume P.L) := by
  rw [P.integrate_sumDensity P.sumDensity_measurable]
  calc
    _ = ∫⁻ l in P.L, ∫⁻ y in P.K, P.sumDensity (y + l) := by
      apply lintegral_lintegral_swap
      exact (P.sumDensity_measurable.comp (measurable_fst.add measurable_snd)).aemeasurable
    _ ≤ ∫⁻ _l in P.L, ∫⁻ _x in P.K, ENNReal.ofReal P.M := by
      apply lintegral_mono
      intro l
      have hi : Measurable (P.L.indicator (1 : Space n → ℝ≥0∞)) :=
        measurable_one.indicator P.compactL.measurableSet
      calc
        _ = ∫⁻ x in P.K, ∫⁻ y in P.K,
            P.L.indicator (1 : Space n → ℝ≥0∞) (y + l - x) := by
          unfold sumDensity
          apply lintegral_lintegral_swap
          exact (hi.comp ((measurable_fst.add measurable_const).sub measurable_snd)).aemeasurable
        _ ≤ _ := lintegral_mono (P.translated_overlap_le l)
    _ = _ := by rw [setLIntegral_const, setLIntegral_const, mul_assoc]

private theorem sumDensity_zero {z : Space n} (hz : z ∉ P.K + P.L) :
    P.sumDensity z = 0 := by
  have h : P.sumDensity z ≤ ∫⁻ _x in P.K, (0 : ℝ≥0∞) := by
    apply setLIntegral_mono measurable_const
    intro x hx
    have hn : z - x ∉ P.L := fun hl => hz ⟨x, hx, z - x, hl, add_sub_cancel x z⟩
    rw [indicator_of_notMem hn]
  rw [lintegral_zero] at h
  exact le_antisymm h bot_le

private theorem sumDensity_ne_top (z : Space n) : P.sumDensity z ≠ ⊤ := by
  have h : P.sumDensity z ≤ ∫⁻ _x in P.K, (1 : ℝ≥0∞) := by
    apply lintegral_mono
    intro x
    exact indicator_le_self P.L (1 : Space n → ℝ≥0∞) (z - x)
  rw [setLIntegral_const, one_mul] at h
  exact (h.trans_lt P.compactK.measure_lt_top).ne

private theorem square_estimate {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    (a + a) * b ≤ b * b + a * a := by
  have hab := ENNReal.mul_ne_top ha hb
  have haa := ENNReal.mul_ne_top ha ha
  have hbb := ENNReal.mul_ne_top hb hb
  rw [add_mul, ← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨hab, hab⟩)
      (ENNReal.add_ne_top.mpr ⟨hbb, haa⟩), ENNReal.toReal_add hab hab,
      ENNReal.toReal_add hbb haa]
  simp only [ENNReal.toReal_mul]
  nlinarith only [sq_nonneg (a.toReal - b.toReal)]

/-- The product of the volumes is bounded by the volume of the sum
times the largest volume of a translated intersection. -/
theorem coarse : volume.real P.K * volume.real P.L ≤ volume.real (P.K + P.L) * P.M := by
  let c := ENNReal.ofReal P.M
  have hc : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsum := P.compactK.add P.compactL
  have hint : (∫⁻ z, (c + c) * P.sumDensity z) ≤
      ∫⁻ z, P.sumDensity z * P.sumDensity z + (P.K + P.L).indicator (fun _ => c * c) z := by
    apply lintegral_mono
    intro z
    dsimp only
    by_cases hz : z ∈ P.K + P.L
    · rw [indicator_of_mem hz]
      exact square_estimate hc (P.sumDensity_ne_top z)
    · rw [P.sumDensity_zero hz, mul_zero]
      exact bot_le
  rw [lintegral_const_mul _ P.sumDensity_measurable, P.sumDensity_mass, add_mul,
    lintegral_add_left (show Measurable (fun z => P.sumDensity z * P.sumDensity z)
      from P.sumDensity_measurable.mul P.sumDensity_measurable),
    lintegral_indicator_const hsum.measurableSet] at hint
  have hf : c * (volume P.K * volume P.L) ≠ ⊤ :=
    ENNReal.mul_ne_top hc (ENNReal.mul_ne_top P.compactK.measure_lt_top.ne P.compactL.measure_lt_top.ne)
  have hle := (ENNReal.add_le_add_iff_left hf).mp
    (hint.trans (add_le_add P.sumDensity_second_moment le_rfl))
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top hc hc) hsum.measure_lt_top.ne) hle
  simp only [ENNReal.toReal_mul, c, ENNReal.toReal_ofReal P.posM.le] at hreal
  apply le_of_mul_le_mul_left _ P.posM
  rw [measureReal_def, measureReal_def, measureReal_def]
  exact hreal.trans_eq (by ring)

end Dar.Bodies
