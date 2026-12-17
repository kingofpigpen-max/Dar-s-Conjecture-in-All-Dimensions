module

public import Dar.SelectionMatrix
public import Dar.CutValuation

@[expose] public section

/-!
# One-sided variation of the overlap

Add tH to the first summand. A uniform upper estimate of the overlap
bounds the numerator of the quotient even if the maximizing translation
moves with t. At a minimum the logarithm of this majorant has nonnegative
right derivative. Its two volume derivatives give the selection cost.
-/

open MeasureTheory Filter Set ConvexBody
open scoped Topology Pointwise

namespace Dar
open Competitor

namespace Selection

variable {n : ℕ} {P : Bodies n} {w : ℝ}

private theorem right_nonneg {f : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivWithinAt f d (Ici 0) 0) (h : ∀ t > 0, f 0 ≤ f t) : 0 ≤ d := by
  have hd' := hd.mono (Ioi_subset_Ici_self (a := (0 : ℝ)))
  apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope'
    (show (0 : ℝ) ∉ Ioi 0 from lt_irrefl 0)).mp hd')
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [slope_def_field, sub_zero]
  exact div_nonneg (sub_nonneg.mpr (h t ht')) ht'.le

/-- Compare the logarithms after canceling the common factor and
the unchanged second volume. -/
private theorem log_comparison (hn : 1 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w n P) {A B a s m : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hP : P.volumes.prodVol = A*B)
    (Q : Bodies n) (ha : Q.volumes.prodVol = a*B) (hs : Q.volumes.sumVol = s)
    (hm : Q.M ≤ m) :
    Real.log P.volumes.sumVol - w * Real.log A ≤
      Real.log s + (2*w-1) * Real.log m - w * Real.log a := by
  have hw₀ : 0 < w := by linarith
  have hd : 0 < 2*w-1 := by linarith
  have hc : 0 < (w ^ w * (1-w) ^ (1-w)) ^ n :=
    pow_pos (mul_pos (Real.rpow_pos_of_pos hw₀ _)
      (Real.rpow_pos_of_pos (sub_pos.mpr hw') _)) _
  have hm₀ := Q.posM.trans_le hm
  have hs₀ := Q.volumes.sum_pos.trans_eq hs
  have ha₀ : 0 < a := pos_of_mul_pos_left (Q.volumes.prod_pos.trans_eq ha) hB.le
  have hmin := (model.best hw hw' (model.products w hw hw')).lower n hn Q
  rw [hp.attained] at hmin
  change P.volumes.quotient w n ≤ Q.volumes.quotient w n at hmin
  have h₁ : P.volumes.maxVol = 1 := hp.normalized
  unfold DarVolumes.quotient at hmin
  rw [ha,hs,hP,h₁,Real.one_rpow,mul_one,mul_assoc,mul_div_assoc,mul_div_assoc] at hmin
  have hpow := Real.rpow_le_rpow Q.posM.le hm hd.le
  have hh := (le_of_mul_le_mul_left hmin hc).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow hs₀.le) (Real.rpow_pos_of_pos (mul_pos ha₀ hB) _).le)
  have hlog := Real.log_le_log (div_pos P.volumes.sum_pos
    (Real.rpow_pos_of_pos (mul_pos hA hB) w)) hh
  rw [Real.log_div P.volumes.sum_pos.ne' (Real.rpow_pos_of_pos (mul_pos hA hB) w).ne',
    Real.log_div (mul_pos hs₀ (Real.rpow_pos_of_pos hm₀ _)).ne'
      (Real.rpow_pos_of_pos (mul_pos ha₀ hB) w).ne',
    Real.log_mul hs₀.ne' (Real.rpow_pos_of_pos hm₀ _).ne',
    Real.log_rpow hm₀, Real.log_rpow (mul_pos hA hB), Real.log_rpow (mul_pos ha₀ hB),
    Real.log_mul hA.ne' hB.ne', Real.log_mul ha₀.ne' hB.ne'] at hlog
  linarith only [hlog]

private theorem right_variation (hn : 1 ≤ n) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w n P)
    {A B X T b : ℝ} (hA : 0 < A) (hB : 0 < B) (hP : P.volumes.prodVol = A*B)
    {a s : ℝ → ℝ} (ha : a 0 = A) (hs : s 0 = P.volumes.sumVol)
    (hax : HasDerivWithinAt a X (Ici 0) 0) (hst : HasDerivWithinAt s T (Ici 0) 0)
    (hq : ∀ t > 0, ∃ Q : Bodies n, Q.volumes.prodVol = a t * B ∧
      Q.volumes.sumVol = s t ∧ Q.M ≤ (1+t*b)^n) :
    w * ((n : ℝ)⁻¹ * X) / A - ((n : ℝ)⁻¹ * T) / P.volumes.sumVol ≤ (2*w-1)*b := by
  let m := fun t : ℝ => (1+t*b)^n
  have hm : m 0 = 1 := by simp [m]
  have hmu : HasDerivWithinAt m ((n : ℝ)*b) (Ici 0) 0 := by
    have hd := (((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add 1).pow n
    exact (show HasDerivAt m ((n : ℝ)*b) 0 by simpa [m,Pi.pow_def] using hd).hasDerivWithinAt
  have hd := (((hst.log (hs.trans_ne P.volumes.sum_pos.ne')).add
    ((hmu.log (hm.trans_ne one_ne_zero)).const_mul (2*w-1))).sub
      ((hax.log (ha.trans_ne hA.ne')).const_mul w))
  have hv : 0 ≤ T / s 0 + (2*w-1) * ((n : ℝ)*b / m 0) - w * (X / a 0) := by
    apply right_nonneg hd
    intro t ht
    obtain ⟨Q,h₁,h₂,h₃⟩ := hq t ht
    simpa only [Pi.sub_apply, Pi.add_apply, hs, ha, hm, Real.log_one, mul_zero, add_zero]
      using log_comparison hn hw hw' hp hA hB hP Q h₁ h₂ h₃
  rw [hs,hm,div_one,ha] at hv
  have hj : (n : ℝ) ≠ 0 := by positivity
  have h₀ := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) hv
  rw [mul_sub, mul_add, mul_left_comm _ (2*w-1), inv_mul_cancel_left₀ hj] at h₀
  simp only [div_eq_mul_inv] at h₀ ⊢
  linarith only [h₀]

end Selection

variable {n : ℕ} {P : Bodies n} {K L C : ConvexBody (E n)} {w : ℝ}

/-- Any upper bound for the overlap radius along a Minkowski ray
gives the corresponding bound for the selection cost. -/
theorem Competitor.Position.overlap_variation (pos : Position P K L C)
    (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1) (hp : (model.data w).Minimizer w n P)
    {H : ConvexBody (E n)} (hH : (0 : E n) ∈ H) {b : ℝ} (_hb : 0 ≤ b)
    (hbound : ∀ t : ℝ, 0 ≤ t → ∀ z : E n,
      volume.real ((↑(K + t • H) : Set (E n)) ∩ (z +ᵥ (L : Set (E n)))) ≤ (1+t*b)^n) :
    Selection.cost w K L H ≤ (2*w-1)*b := by
  have hn' : 1 ≤ n := by omega
  have hA : 0 < volume.real (K : Set (E n)) := pos.left.symm ▸ P.posM.trans_le P.max_le.1
  have hB : 0 < volume.real (L : Set (E n)) := pos.right.symm ▸ P.posM.trans_le P.max_le.2
  have hv : P.volumes.prodVol =
      volume.real (K : Set (E n)) * volume.real (L : Set (E n)) := by
    rw [pos.left,pos.right]
    rfl
  have hzero : (0 : ℝ) • H = 0 := by
    apply ConvexBody.ext
    rw [coe_smul]
    exact Set.zero_smul_set H.nonempty
  unfold Selection.cost Dual.pair
  rw [pos.sum]
  refine Selection.right_variation hn' hw hw' hp hA hB hv
    ?_ ?_ (Cut.derivative hn' K H) (Cut.derivative hn' (K+L) H) ?_
  · rw [max_self, hzero, add_zero]
  · rw [max_self, hzero, add_zero, pos.sum]
  · intro t ht
    rw [max_eq_left ht.le]
    have hi := pos.inside
    rw [pos.inter, interior_inter] at hi
    have hi' : 0 ∈ interior (↑(K + t • H) : Set (E n)) := by
      rw [coe_add, coe_smul]
      exact interior_mono (show (K : Set (E n)) ⊆ (K : Set _) + t • (H : Set _) from
        fun x hx => ⟨x, hx, 0, ⟨0,hH,smul_zero _⟩, add_zero x⟩) hi.1
    obtain ⟨Q,z,Z,hV,hS,hM,hZ⟩ := candidate
      ((Convex.isOriginConvexBody_toConvexBody_iff (K+t • H)).mpr hi')
      ((Convex.isOriginConvexBody_toConvexBody_iff L).mpr hi.2)
    rw [← coe_add, add_right_comm] at hS
    refine ⟨Q,hV,hS,hM.trans_le ?_⟩
    rw [hZ]
    exact hbound t ht.le z

end Dar
