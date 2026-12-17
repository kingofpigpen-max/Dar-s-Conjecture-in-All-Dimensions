module

public import Dar.Bodies
public import Mathlib.Algebra.Order.Group.Pointwise.Interval

@[expose] public section

/-!
# Dar's inequality for axis-parallel boxes

The lower corners are arbitrary. Aligning the lower corners realizes the
maximum intersection, whose side lengths are the coordinatewise minima.
The multiplicative form of the interval inequality can then be multiplied
over the coordinates. Crossed products of cubes give equality.
-/

open MeasureTheory Set
open scoped Pointwise

namespace Dar.Boxes

variable {n : ℕ}

/-- Closed box with lower corner u and side lengths a. -/
def box (u a : Space n) : Set (Space n) := Icc u (u + a)

variable (u v : Space n) {a b : Space n}

theorem volume_box (ha : ∀ i, 0 < a i) :
    volume.real (box u a) = ∏ i, a i := by
  have h : u ≤ u + a := fun i => le_add_of_nonneg_right (ha i).le
  rw [box, measureReal_def, Real.volume_Icc_pi_toReal h]
  simp only [Pi.add_apply, add_sub_cancel_left]

theorem interior_box (ha : ∀ i, 0 < a i) : (interior (box u a)).Nonempty := by
  refine ⟨fun i => u i + a i / 2, mem_interior_iff_mem_nhds.mpr ?_⟩
  exact pi_Icc_mem_nhds' (fun i => lt_add_of_pos_right _ (half_pos (ha i)))
    (fun i => add_lt_add_right (half_lt_self (ha i)) _)

theorem sum_box (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    box u a + box v b = box (u + v) (a + b) := by
  unfold box
  rw [show u + v + (a + b) = (u + a) + (v + b) by abel]
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩
  · intro hz
    have h (i : Fin n) : ∃ x ∈ Icc (u i) (u i + a i), ∃ y ∈ Icc (v i) (v i + b i),
        x + y = z i := by
      rw [← Set.mem_add, Icc_add_Icc (le_add_of_nonneg_right (ha i).le)
        (le_add_of_nonneg_right (hb i).le)]
      exact ⟨hz.1 i, hz.2 i⟩
    choose x hx y hy he using h
    exact ⟨x, ⟨fun i => (hx i).1, fun i => (hx i).2⟩, y,
      ⟨fun i => (hy i).1, fun i => (hy i).2⟩, funext he⟩

private theorem intersection_subset (z : Space n) (a b : Space n) :
    box u a ∩ shift z (box v b) ⊆ box (u ⊔ (z + v)) (a ⊓ b) := by
  rw [box, shift, box, image_const_add_Icc, ← add_assoc, Icc_inter_Icc, box, add_inf]
  apply Icc_subset_Icc le_rfl
  exact inf_le_inf (add_le_add_left le_sup_left _) (add_le_add_left le_sup_right _)

/-- The maximum translated intersection is the product of the shorter
lengths in each coordinate, regardless of which box has the shorter side. -/
theorem maximum_box (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    IsGreatest (range fun z => volume.real (box u a ∩ shift z (box v b)))
      (∏ i, min (a i) (b i)) := by
  have hm : ∀ i, 0 < (a ⊓ b) i := fun i => lt_min (ha i) (hb i)
  constructor
  · refine ⟨u - v, ?_⟩
    dsimp only
    rw [box, shift, box, image_const_add_Icc, ← add_assoc, sub_add_cancel,
      Icc_inter_Icc, sup_idem, ← add_inf]
    exact volume_box u hm
  · rintro _ ⟨z, rfl⟩
    exact (measureReal_mono (μ := volume) (intersection_subset u v z a b)
      (isCompact_Icc.measure_lt_top.ne)).trans_eq (volume_box _ hm)

/-- A pair of boxes with its computed maximum, in the notation of Theorem 1.1. -/
noncomputable def pair (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) : Bodies n where
  K := box u a
  L := box v b
  compactK := isCompact_Icc
  compactL := isCompact_Icc
  convexK := convex_Icc _ _
  convexL := convex_Icc _ _
  intK := interior_box u ha
  intL := interior_box v hb
  M := ∏ i, min (a i) (b i)
  maximum := maximum_box u v ha hb
  posM := Finset.prod_pos fun i _ => lt_min (ha i) (hb i)
  posSum := by
    have h : ∀ i, 0 < (a + b) i := fun i => add_pos (ha i) (hb i)
    rw [sum_box u v ha hb, volume_box _ h]
    exact Finset.prod_pos fun i _ => h i

private theorem interval_product {a b w : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw : 1 / 2 < w) (hw' : w < 1) :
    (a * b) ^ w ≤ (w ^ w * (1 - w) ^ (1 - w)) * (a + b) * min a b ^ (2 * w - 1) := by
  have h : min a b + a * b / min a b = a + b := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, mul_div_cancel_left₀ _ ha.ne']
    · rw [min_eq_right hba, mul_div_cancel_right₀ _ hb.ne', add_comm]
  exact (dar_iff_product (lt_min ha hb) (min_le_left _ _) (min_le_right _ _)).mp h.le w hw hw'

/-- Theorem 1.1 for arbitrary axis-parallel boxes in positive dimension. -/
theorem dar (hn : 0 < n) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    (pair u v ha hb).Bound := by
  let P := pair u v ha hb
  apply (dar_volume_iff_product hn P.posM P.max_le.1 P.max_le.2 P.posSum.le).mpr
  intro w hw hw'
  let c := w ^ w * (1 - w) ^ (1 - w)
  change (volume.real (box u a) * volume.real (box v b)) ^ w ≤
    c ^ n * volume.real (box u a + box v b) * (∏ i, min (a i) (b i)) ^ (2 * w - 1)
  have hs : ∀ i, 0 < (a + b) i := fun i => add_pos (ha i) (hb i)
  rw [volume_box u ha, volume_box v hb, sum_box u v ha hb, volume_box _ hs]
  calc
    _ = ∏ i, (a i * b i) ^ w := by
      rw [Real.finsetProd_rpow _ _ (fun i _ => (mul_pos (ha i) (hb i)).le),
        Finset.prod_mul_distrib]
    _ ≤ ∏ i, c * (a i + b i) * min (a i) (b i) ^ (2 * w - 1) :=
      Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (mul_pos (ha i) (hb i)).le w)
        (fun i _ => interval_product (ha i) (hb i) hw hw')
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin,
        Real.finsetProd_rpow _ _ (fun i _ => (lt_min (ha i) (hb i)).le)]
      rfl

/-- For an existing pair, it suffices to identify the sets with boxes.
Uniqueness of the greatest overlap identifies the stored maximum. -/
theorem dar_of_boxes (P : Bodies n) (hn : 0 < n) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hK : P.K = box u a) (hL : P.L = box v b) : P.Bound := by
  have h := P.maximum
  rw [hK, hL] at h
  rw [Bodies.Bound, hK, hL, h.unique (maximum_box u v ha hb)]
  exact dar u v hn ha hb

/-- One box has length t in the first k coordinates and length one in
the others. The other box has the reverse pattern. -/
noncomputable def crossed (k : ℕ) {t : ℝ} (ht : 1 ≤ t) : Bodies n :=
  pair u v (a := fun i => if i.val < k then t else 1)
    (b := fun i => if i.val < k then 1 else t)
    (fun i => by split <;> linarith)
    (fun i => by split <;> linarith)

/-- Crossed products of cubes attain equality for every coordinate split. -/
theorem crossed_cubes (hn : 0 < n) (k : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    let P := crossed u v k ht
    P.M = 1 ∧ volume.real P.K * volume.real P.L = t ^ n ∧
      volume.real (P.K + P.L) = (1 + t) ^ n ∧
      P.M ^ (n : ℝ)⁻¹ + (volume.real P.K * volume.real P.L) ^ (n : ℝ)⁻¹ /
        P.M ^ (n : ℝ)⁻¹ = volume.real (P.K + P.L) ^ (n : ℝ)⁻¹ := by
  let a : Space n := fun i => if i.val < k then t else 1
  let b : Space n := fun i => if i.val < k then 1 else t
  have ha : ∀ i, 0 < a i := by intro i; unfold a; split <;> linarith
  have hb : ∀ i, 0 < b i := by intro i; unfold b; split <;> linarith
  let P := crossed u v k ht
  have hm : P.M = 1 := by
    change (∏ i, min (a i) (b i)) = 1
    apply Finset.prod_eq_one
    intro i _
    by_cases h : i.val < k <;> simp [a, b, h, min_eq_left ht, min_eq_right ht]
  have hp : volume.real P.K * volume.real P.L = t ^ n := by
    change volume.real (box u a) * volume.real (box v b) = t ^ n
    rw [volume_box u ha, volume_box v hb, ← Finset.prod_mul_distrib]
    have he (i : Fin n) : a i * b i = t := by by_cases h : i.val < k <;> simp [a, b, h]
    simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hs : volume.real (P.K + P.L) = (1 + t) ^ n := by
    change volume.real (box u a + box v b) = _
    have hpos : ∀ i, 0 < (a + b) i := fun i => add_pos (ha i) (hb i)
    rw [sum_box u v ha hb, volume_box _ hpos]
    have he (i : Fin n) : (a + b) i = 1 + t := by
      by_cases h : i.val < k <;> simp [a, b, h, add_comm]
    simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine ⟨hm, hp, hs, ?_⟩
  rw [hm, hp, hs, Real.one_rpow, div_one, Real.pow_rpow_inv_natCast (by linarith) hn.ne',
    Real.pow_rpow_inv_natCast (by linarith) hn.ne']

end Dar.Boxes
