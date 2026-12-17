module

public import Dar.Coarse
public import Dar.Products

@[expose] public section

/-!
# A uniform positive lower bound on the best constant

The coarse convolution inequality controls the denominator of the
quotient. The resulting bound is independent of attainment.
-/

open MeasureTheory Set
open scoped Pointwise

namespace Dar

namespace Bodies

variable {n : ℕ} (P : Bodies n)

theorem overlap_le_sum : P.M ≤ volume.real (P.K + P.L) := by
  obtain ⟨y, hy⟩ := P.intL
  have hsub : shift y P.K ⊆ P.K + P.L := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, y, interior_subset hy, add_comm _ _⟩
  have hv := measureReal_mono hsub (P.compactK.add P.compactL).measure_lt_top.ne (μ := volume)
  rw [shift, Measure.real, image_add_left, measure_preimage_add] at hv
  exact P.max_le.1.trans hv

/-- The quantitative form also prevents a minimizing sequence normalized
by |K+L| = 1 from losing all its overlap. -/
theorem quotient_lower {w : ℝ} (hw : 1 / 2 < w) (hw' : w < 1) :
    (w ^ w * (1-w) ^ (1-w)) ^ n *
      (P.volumes.sumVol / P.M) ^ (1-w) ≤ P.volumes.quotient w n := by
  have hw₀ : 0 < w := by linarith
  have hr : 0 < 1-w := sub_pos.mpr hw'
  have hs := P.volumes.sum_pos
  have hm := P.posM
  have hV : P.volumes.prodVol ≤ P.volumes.sumVol * P.M := P.coarse
  have h := Real.rpow_le_rpow P.volumes.prod_pos.le hV hw₀.le
  change _ ≤ _ * P.volumes.sumVol * P.M ^ (2*w-1) / P.volumes.prodVol ^ w
  rw [le_div_iff₀ (Real.rpow_pos_of_pos P.volumes.prod_pos _)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [Real.mul_rpow hs.le hm.le, Real.div_rpow hs.le hm.le]
  have hx : P.volumes.sumVol ^ (1-w) * P.volumes.sumVol ^ w = P.volumes.sumVol := by
    rw [← Real.rpow_add hs, sub_add_cancel, Real.rpow_one]
  have hy : P.M ^ w = P.M ^ (1-w) * P.M ^ (2*w-1) := by
    rw [← Real.rpow_add hm]; ring_nf
  rw [hy]
  have hp := Real.rpow_pos_of_pos hm (1-w)
  calc
    _ = (w ^ w * (1-w) ^ (1-w)) ^ n *
        (P.volumes.sumVol ^ (1-w) * P.volumes.sumVol ^ w) * P.M ^ (2*w-1) := by
      field_simp
    _ = _ := by rw [hx]

end Bodies

/-- The bounds on D require no variational, topological or planar hypotheses. -/
theorem Geometry.best_bounds (G : Geometry) {w : ℝ} (hw : 1 / 2 < w) (hw' : w < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    0 < (w ^ w * (1-w) ^ (1-w)) ^ n ∧
    (w ^ w * (1-w) ^ (1-w)) ^ n ≤ (G.data w).D n ∧ (G.data w).D n ≤ 1 := by
  have hw₀ : 0 < w := by linarith
  have hr : 0 < 1-w := sub_pos.mpr hw'
  have hc : 0 < (w ^ w * (1-w) ^ (1-w)) ^ n := by positivity
  have p := G.products w hw hw'
  have best := G.best hw hw' p
  refine ⟨hc, best.greatest n hn _ ?_, (G.data w).best_le_one hw hw' best p hn⟩
  intro P
  have h : 1 ≤ P.volumes.sumVol / P.M := (one_le_div P.posM).mpr P.overlap_le_sum
  exact (le_mul_of_one_le_right hc.le (Real.one_le_rpow h hr.le)).trans (P.quotient_lower hw hw')

end Dar
