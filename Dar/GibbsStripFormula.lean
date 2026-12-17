module

public import Dar.GibbsStripIntegrals

@[expose] public section

/-!
# The integrated homotopy identity on the strip
-/

open Set MeasureTheory
open scoped ContDiff

namespace Dar.Gibbs

open Competitor

noncomputable section

variable {n k : ℕ}

namespace Strip


variable {J : Set (E n)} (hJ : IsCompact J) {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ)
  (hs : tsupport φ ⊆ J) {α : D n → Form n (k+1)}
  (e : Fin (k+1) → E n)

include hJ hφ hs in
theorem spatial (s : ℝ)
    (ha : ∀ y ∈ J, ContDiffAt ℝ ∞ α (s,y)) (hc : ∀ y ∈ J, extDeriv α (s,y) = 0) :
    (∫ y in J, φ y * fderiv ℝ (fun p => α p (frame e)) (s,y) (1,0)) =
    -(∫ y in J, ∑ i : Fin (k+1), (-1:ℝ)^i.val * fderiv ℝ φ y (e i) *
        α (s,y) (tilted e i)) := by
  let g (i : Fin (k+1)) (y) := α (s,y) (tilted e i)
  have hg (i) (y) (hy : y ∈ J) : ContDiffAt ℝ ∞ (g i) y :=
    (eval_smooth (ha y hy) (tilted e i)).comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hb (i) := by_parts hJ hφ hs (hg i) (e i)
  let a (i : Fin (k+1)) y := (-1:ℝ)^i.val * (φ y * fderiv ℝ (g i) y (e i))
  let b (i : Fin (k+1)) y := (-1:ℝ)^i.val * (fderiv ℝ φ y (e i) * g i y)
  have he (y) (hy : y ∈ J) :
      φ y * fderiv ℝ (fun p => α p (frame e)) (s,y) (1,0) = ∑ i, a i y := by
    rw [closed e ((ha y hy).differentiableAt (by simp)) (hc y hy),Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := space_deriv ((eval_smooth (ha y hy) (tilted e i)).differentiableAt (by simp)) (e i)
    rw [mul_left_comm,← h]
  have hf : (∫ y in J, ∑ i, a i y) = -(∫ y in J, ∑ i, b i y) := by
    rw [integral_finsetSum _ (fun i _ => (hb i).1.const_mul ((-1:ℝ)^i.val)),
      integral_finsetSum _ (fun i _ => (hb i).2.1.const_mul ((-1:ℝ)^i.val)),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [integral_const_mul,(hb i).2.2,mul_neg]
  exact (setIntegral_congr_fun hJ.measurableSet he).trans (hf.trans (by simp only [b,g,mul_assoc]))

include hJ hφ hs in
theorem formula
    (ha : ∀ s ∈ Icc (0:ℝ) 1, ∀ y ∈ J, ContDiffAt ℝ ∞ α (s,y))
    (hc : ∀ s ∈ Icc (0:ℝ) 1, ∀ y ∈ J, extDeriv α (s,y) = 0) :
    (∫ y in J, φ y * (α (1,y) (frame e) - α (0,y) (frame e))) =
    -(∫ s in Icc (0:ℝ) 1, ∫ y in J, ∑ i : Fin (k+1), (-1:ℝ)^i.val *
      fderiv ℝ φ y (e i) * α (s,y) (tilted e i)) := by
  rw [← integral_neg]
  exact (endpoints hJ hφ (f := fun p => α p (frame e))
    (fun s h y hy => eval_smooth (ha s h y hy) _)).trans
    (setIntegral_congr_fun measurableSet_Icc fun s h => spatial hJ hφ hs e s (ha s h) (hc s h))

end Strip

end

end Dar.Gibbs
