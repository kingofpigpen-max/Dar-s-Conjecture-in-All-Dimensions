module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The upper envelope in Dar's inequality

Let a, b, m and d be the nth roots of the volumes of two bodies, their
maximum intersection and their Minkowski sum, respectively. The optimal
weight belongs to [1/2, 1). Continuity at the left endpoint allows one to
use just the weights in (1/2, 1), even when the two bodies coincide.
-/

namespace Dar

/-- The geometric mean with weights 1 − w and w and arithmetic mean m + ab/m. -/
noncomputable def weightedTerm (a b m w : ℝ) : ℝ :=
  (m / (1 - w)) ^ (1 - w) * ((a * b / m) / w) ^ w

variable {a b m d w : ℝ}

/-- The expression in the paper, with c = w^w (1 − w)^(1 − w) and δ = 2w − 1. -/
theorem weightedTerm_eq (hm : 0 < m) (hab : 0 < a * b)
    (hw : 0 < w) (hw₁ : w < 1) :
    weightedTerm a b m w =
      (w ^ w * (1 - w) ^ (1 - w))⁻¹ * m ^ (-(2 * w - 1)) * (a * b) ^ w := by
  have hρ := sub_pos.mpr hw₁
  rw [weightedTerm, Real.div_rpow hm.le hρ.le, Real.div_rpow (div_pos hab hm).le hw.le,
    Real.div_rpow hab.le hm.le, show -(2 * w - 1) = 1 - w - w by ring,
    Real.rpow_sub hm (1 - w) w]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Weighted arithmetic–geometric mean inequality for a fixed weight. -/
theorem weightedTerm_le (hm : 0 < m) (hab : 0 < a * b)
    (hw : 0 < w) (hw₁ : w < 1) :
    weightedTerm a b m w ≤ m + a * b / m := by
  have hρ := sub_pos.mpr hw₁
  calc
    weightedTerm a b m w ≤ (1 - w) * (m / (1 - w)) + w * ((a * b / m) / w) :=
      Real.geom_mean_le_arith_mean2_weighted hρ.le hw.le (div_pos hm hρ).le
        (div_pos (div_pos hab hm) hw).le (by ring)
    _ = _ := by rw [mul_div_cancel₀ _ hρ.ne', mul_div_cancel₀ _ hw.ne']

/-- At the optimal weight the arguments of the two real powers coincide. -/
theorem weightedTerm_optimal (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) :
    weightedTerm a b m (a * b / (m ^ 2 + a * b)) = m + a * b / m := by
  have hs : 0 < m ^ 2 + a * b := by positivity
  have hρ : 1 - a * b / (m ^ 2 + a * b) = m ^ 2 / (m ^ 2 + a * b) := by
    field_simp; ring
  have hx : m / (1 - a * b / (m ^ 2 + a * b)) = m + a * b / m := by
    rw [hρ]
    field_simp
  have hy : (a * b / m) / (a * b / (m ^ 2 + a * b)) = m + a * b / m := by
    field_simp
  rw [weightedTerm, hx, hy, ← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]

/-- If m² < ab the optimum is attained in the open interval. -/
theorem optimalWeight_mem (hm : 0 < m) (h : m ^ 2 < a * b) :
    a * b / (m ^ 2 + a * b) ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
  have hm₂ := sq_pos_of_pos hm
  have hs : 0 < m ^ 2 + a * b := by linarith
  exact ⟨(lt_div_iff₀ hs).mpr (by linarith), (div_lt_iff₀ hs).mpr (by linarith)⟩

theorem weightedTerm_continuousAt (a b m : ℝ) (hw : 0 < w) (hw₁ : w < 1) :
    ContinuousAt (weightedTerm a b m) w := by
  have hρ := sub_pos.mpr hw₁
  have hsub : ContinuousAt (fun t : ℝ => 1 - t) w :=
    continuousAt_const.sub continuousAt_id
  have hx : ContinuousAt (fun t : ℝ => m / (1 - t)) w :=
    continuousAt_const.div hsub hρ.ne'
  have hy : ContinuousAt (fun t : ℝ => (a * b / m) / t) w :=
    continuousAt_const.div continuousAt_id hw.ne'
  exact (hx.rpow hsub (Or.inr hρ)).mul (hy.rpow continuousAt_id (Or.inr hw))

/-- A bound for every weight in the open interval also bounds the optimal value.
The closure argument covers ab = m² without a Brunn–Minkowski hypothesis. -/
theorem dar_iff_weighted (hm : 0 < m) (hma : m ≤ a) (hmb : m ≤ b) :
    m + a * b / m ≤ d ↔ ∀ w : ℝ, 1 / 2 < w → w < 1 → weightedTerm a b m w ≤ d := by
  have ha := hm.trans_le hma
  have hb := hm.trans_le hmb
  constructor
  · intro hd w hw hw₁
    exact (weightedTerm_le hm (mul_pos ha hb) (by linarith) hw₁).trans hd
  · intro h
    let p := a * b / (m ^ 2 + a * b)
    have hs : 0 < m ^ 2 + a * b := by positivity
    have hprod : m ^ 2 ≤ a * b := by
      rw [sq]
      exact mul_le_mul hma hmb hm.le ha.le
    have hp : 1 / 2 ≤ p := (le_div_iff₀ hs).mpr (by linarith)
    have hp₁ : p < 1 := (div_lt_iff₀ hs).mpr (by linarith [sq_pos_of_pos hm])
    have hmemp : p ∈ closure (Set.Ioo (1 / 2 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      exact ⟨hp, hp₁.le⟩
    have hcont := weightedTerm_continuousAt a b m (by linarith : 0 < p) hp₁
    have hsub : weightedTerm a b m '' Set.Ioo (1 / 2 : ℝ) 1 ⊆ Set.Iic d := by
      rintro _ ⟨w, hw, rfl⟩
      exact h w hw.1 hw.2
    rw [← weightedTerm_optimal hm ha hb]
    exact closure_minimal hsub isClosed_Iic (hcont.continuousWithinAt.mem_closure_image hmemp)

/-- Dar's expression is the supremum of the weighted geometric means. -/
theorem dar_envelope (hm : 0 < m) (hma : m ≤ a) (hmb : m ≤ b) :
    m + a * b / m = sSup (weightedTerm a b m '' Set.Ioo (1 / 2 : ℝ) 1) := by
  have hlub : IsLUB (weightedTerm a b m '' Set.Ioo (1 / 2 : ℝ) 1) (m + a * b / m) := by
    constructor
    · rintro _ ⟨w, hw, rfl⟩
      exact (dar_iff_weighted hm hma hmb).mp le_rfl w hw.1 hw.2
    · intro d hd
      apply (dar_iff_weighted hm hma hmb).mpr
      intro w hw hw₁
      exact hd ⟨w, ⟨hw, hw₁⟩, rfl⟩
  exact (hlub.csSup_eq ⟨_, 3 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩).symm

/-- The envelope in the normalization used for the induction. -/
theorem dar_envelope_explicit (hm : 0 < m) (hma : m ≤ a) (hmb : m ≤ b) :
    m + a * b / m = sSup ((fun w : ℝ =>
      (w ^ w * (1 - w) ^ (1 - w))⁻¹ * m ^ (-(2 * w - 1)) * (a * b) ^ w)
      '' Set.Ioo (1 / 2 : ℝ) 1) := by
  rw [dar_envelope hm hma hmb]
  apply congrArg sSup
  apply Set.image_congr
  intro w hw
  exact weightedTerm_eq hm (mul_pos (hm.trans_le hma) (hm.trans_le hmb))
    (by linarith [hw.1]) hw.2

/-- Equivalence with the family of multiplicative inequalities after taking nth roots. -/
theorem dar_iff_product (hm : 0 < m) (hma : m ≤ a) (hmb : m ≤ b) :
    m + a * b / m ≤ d ↔ ∀ w : ℝ, 1 / 2 < w → w < 1 →
      (a * b) ^ w ≤ (w ^ w * (1 - w) ^ (1 - w)) * d * m ^ (2 * w - 1) := by
  rw [dar_iff_weighted hm hma hmb]
  refine forall_congr' fun w => forall_congr' fun hw => forall_congr' fun hw₁ => ?_
  have hw₀ : 0 < w := by linarith
  have hρ := sub_pos.mpr hw₁
  have hc : 0 < w ^ w * (1 - w) ^ (1 - w) := by positivity
  have hδ : 0 < m ^ (2 * w - 1) := Real.rpow_pos_of_pos hm _
  rw [weightedTerm_eq hm (mul_pos (hm.trans_le hma) (hm.trans_le hmb)) hw₀ hw₁,
    Real.rpow_neg hm.le, mul_assoc, inv_mul_le_iff₀ hc, inv_mul_le_iff₀ hδ]
  ring_nf

/-- In this statement a, b, m and d denote the volumes themselves. -/
theorem dar_volume_iff_product {n : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hma : m ≤ a) (hmb : m ≤ b) (hd : 0 ≤ d) :
    m ^ ((n : ℝ)⁻¹) + (a * b) ^ ((n : ℝ)⁻¹) / m ^ ((n : ℝ)⁻¹) ≤ d ^ ((n : ℝ)⁻¹) ↔
    ∀ w : ℝ, 1 / 2 < w → w < 1 →
      (a * b) ^ w ≤ (w ^ w * (1 - w) ^ (1 - w)) ^ n * d * m ^ (2 * w - 1) := by
  have ha := hm.trans_le hma
  have hb := hm.trans_le hmb
  have hr : 0 ≤ (n : ℝ)⁻¹ := by positivity
  rw [Real.mul_rpow ha.le hb.le, dar_iff_product (Real.rpow_pos_of_pos hm _)
    (Real.rpow_le_rpow hm.le hma hr) (Real.rpow_le_rpow hm.le hmb hr)]
  refine forall_congr' fun w => forall_congr' fun hw => forall_congr' fun hw₁ => ?_
  have hw₀ : 0 < w := by linarith
  have hρ := sub_pos.mpr hw₁
  have hc : 0 ≤ w ^ w * (1 - w) ^ (1 - w) := by positivity
  rw [← Real.mul_rpow ha.le hb.le,
    ← pow_le_pow_iff_left₀ (by positivity) (by positivity) hn.ne',
    Real.rpow_pow_comm (by positivity) w n, Real.rpow_inv_natCast_pow (mul_pos ha hb).le hn.ne',
    mul_pow, mul_pow, Real.rpow_inv_natCast_pow hd hn.ne',
    Real.rpow_pow_comm (by positivity) (2 * w - 1) n, Real.rpow_inv_natCast_pow hm.le hn.ne']

end Dar
