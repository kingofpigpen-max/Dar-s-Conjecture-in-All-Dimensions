module

public import Dar.Compactness
public import Dar.Lower
public import Dar.Normalization
public import Dar.Rounding

@[expose] public section

/-!
# Attainment of the best constant

First put a maximizing intersection through zero. Round the sum by a
maximal determinant frame. Both summands then lie in the unit cube and
the volume of the sum is bounded below uniformly in the pair. The coarse
inequality gives a positive lower bound for the overlap along the tail
of any minimizing sequence. Apply Blaschke selection and finally dilate
the limiting pair to give its intersection volume one.
-/

open Filter MeasureTheory Set Topology
open scoped Pointwise

namespace Dar

namespace Bodies

variable {n : ℕ}

/-- The normalization preserves the quotient and maximum position. -/
theorem exists_round_pair (hn : 1 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (P : Bodies n) (w : ℝ), ∃ Q : Bodies n,
      (∀ x ∈ Q.K ∪ Q.L, ‖x‖ ≤ 1) ∧ δ ≤ Q.volumes.sumVol ∧
      volume.real (Q.K ∩ Q.L) = Q.M ∧ Q.volumes.quotient w n = P.volumes.quotient w n := by
  obtain ⟨δ, hδ, hr⟩ := exists_round_image hn
  refine ⟨δ, hδ, fun P w => ?_⟩
  obtain ⟨T, hz, hp, ht⟩ := P.exists_centered w
  have hk : T.K ⊆ T.K + T.L := fun x hx => ⟨x, hx, 0, hz.2, add_zero x⟩
  have hl : T.L ⊆ T.K + T.L := fun x hx => ⟨0, hz.1, x, hx, zero_add x⟩
  obtain ⟨e, hs, hb⟩ := hr (T.K + T.L) (T.compactK.add T.compactL)
    (T.convexK.add T.convexL) (T.intK.mono (interior_mono hk)) (hk hz.1)
  let c := |LinearMap.det (e : Space n →ₗ[ℝ] Space n)|
  have hv (S : Set (Space n)) : volume.real (e '' S) = c * volume.real S := by
    rw [Measure.real, Measure.addHaar_image_continuousLinearEquiv, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _)]
    rfl
  have hc : 0 < c := by
    have hpos := hδ.trans_le hs
    rw [hv] at hpos
    exact pos_of_mul_pos_left hpos T.posSum.le
  obtain ⟨Q, hK, hL, hi, _, hq⟩ := T.exists_linear_image w hp e hc hv
  refine ⟨Q, ?_, ?_, hi, hq.trans ht⟩
  · rw [hK, hL, ← Set.image_union]
    rintro _ ⟨x, hx, rfl⟩
    exact hb x (union_subset hk hl hx)
  · change δ ≤ volume.real (Q.K + Q.L)
    rw [hK, hL, ← Set.image_add e]
    exact hs

/-- A lower bound for the volume of the sum excludes vanishing overlap
on any fixed bounded sublevel of the quotient. -/
theorem overlap_lower_of_quotient_le {w C δ : ℝ} (hw : 1 / 2 < w) (hw' : w < 1)
    (hC : 0 < C) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P : Bodies n, δ ≤ P.volumes.sumVol →
      P.volumes.quotient w n ≤ C → ε ≤ P.M := by
  let c := (w ^ w * (1 - w) ^ (1 - w)) ^ n
  have hw₀ : 0 < w := by linarith
  have hr := sub_pos.mpr hw'
  have hc : 0 < c := by unfold c; positivity
  let b := (C / c) ^ (1 - w)⁻¹
  have hb : 0 < b := Real.rpow_pos_of_pos (div_pos hC hc) _
  refine ⟨δ / b, div_pos hδ hb, fun P hs hq => ?_⟩
  have ht : P.volumes.sumVol / P.M ≤ b := by
    apply (Real.le_rpow_inv_iff_of_pos (div_pos P.volumes.sum_pos P.posM).le
      (div_pos hC hc).le hr).mpr
    rw [le_div_iff₀ hc, mul_comm]
    exact (P.quotient_lower hw hw').trans hq
  rw [div_le_iff₀ hb, mul_comm]
  exact hs.trans ((div_le_iff₀ P.posM).mp ht)

end Bodies

/-- Attainment in every positive dimension, in maximum position and at
unit overlap. This includes the case in which the infimum is one. -/
theorem Geometry.exists_minimizer (G : Geometry) {w : ℝ} (hw : 1 / 2 < w) (hw' : w < 1)
    {n : ℕ} (hn : 1 ≤ n) : ∃ P : Bodies n, (G.data w).Minimizer w n P := by
  have prod := G.products w hw hw'
  have best := G.best hw hw' prod
  have inhab : ∀ j, 1 ≤ j → Nonempty (Bodies j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact ⟨prod.interval.choose⟩
    | succ j hj ih => exact ⟨(prod.prism j hj ih.some).choose⟩
  let f := fun P : Bodies n => P.volumes.quotient w n
  have hne : (range f).Nonempty := ⟨_, (inhab n hn).some, rfl⟩
  have hb : BddBelow (range f) := by
    refine ⟨(G.data w).D n, ?_⟩
    rintro _ ⟨P, rfl⟩
    exact best.lower n hn P
  obtain ⟨a, _, ha, hmem⟩ := exists_seq_tendsto_sInf hne hb
  change Tendsto a atTop (𝓝 ((G.data w).D n)) at ha
  obtain ⟨δ, hδ, hr⟩ := Bodies.exists_round_pair hn
  have hex (i : ℕ) : ∃ Q : Bodies n, (∀ x ∈ Q.K ∪ Q.L, ‖x‖ ≤ 1) ∧
      δ ≤ Q.volumes.sumVol ∧ volume.real (Q.K ∩ Q.L) = Q.M ∧ Q.volumes.quotient w n = a i := by
    obtain ⟨P, he⟩ := hmem i
    obtain ⟨Q, h₁, h₂, h₃, h₄⟩ := hr P w
    exact ⟨Q, h₁, h₂, h₃, h₄.trans he⟩
  choose A hx hs hp hq using hex
  obtain ⟨ε, he, hε⟩ := Bodies.overlap_lower_of_quotient_le (n := n) hw hw'
    (by norm_num : (0 : ℝ) < 2) hδ
  have hlt := ((G.best_bounds hw hw' hn).2.2).trans_lt (by norm_num : (1 : ℝ) < 2)
  have hm : ∀ᶠ i in atTop, ε ≤ (A i).M := by
    filter_upwards [ha.eventually (gt_mem_nhds hlt)] with i hi
    exact hε (A i) (hs i) ((hq i).le.trans hi.le)
  have hd : Tendsto (fun i => (A i).volumes.quotient w n) atTop (𝓝 ((G.data w).D n)) :=
    ha.congr' (Eventually.of_forall fun i => (hq i).symm)
  obtain ⟨P, hi, hv⟩ :=
    Bodies.attained_of_bounded_sequence A zero_le_one hx he hm hp hd
  obtain ⟨Q, hi', hm', hq'⟩ := P.exists_unit_overlap hn w hi
  exact ⟨Q, hi', hm', (hq'.trans hv).symm⟩

end Dar
