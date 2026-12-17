module

public import Dar.WeightedEnvelope
public import Dar.WeightedHomotopy
public import Dar.GibbsData

@[expose] public section

/-!
# Uniform bound for the flux with one Lipschitz differential
-/

open Set Metric MeasureTheory Filter
open scoped ContDiff NNReal

namespace Dar.Gibbs.Weighted
open Competitor

noncomputable section

variable {n k : ℕ} {F : E n → ℝ} {h s : ℝ} {J U D : Set (E n)}
  {Γ : E n → E n} {K L P : ℝ≥0} {φ ψ g : E n → ℝ}
  {α : E n → Form n (k+1)} {M B G : ℝ}

def speedSum (L : ℝ≥0) (e : Fin (k+2) → E n) :=
  ∑ i : Fin (k+2), ∑ j : Fin (k+1), speed L (e ∘ i.succAbove ∘ j.succAbove)

theorem speedSum_nonneg (L : ℝ≥0) (e : Fin (k+2) → E n) :
    0 ≤ speedSum L e := Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => speed_nonneg _ _

def testBound (M : ℝ) (P : ℝ≥0) (e : Fin (k+2) → E n) :=
  ∑ i : Fin (k+2), |M| * ‖e i‖ * ∑ j : Fin (k+1), (P:ℝ) * ‖(e ∘ i.succAbove) j‖

theorem testBound_nonneg (M : ℝ) (P : ℝ≥0) (e : Fin (k+2) → E n) :
    0 ≤ testBound M P e := by unfold testBound; positivity

private theorem speed_le (L : ℝ≥0) (e : Fin (k+2) → E n)
    (i : Fin (k+2)) (j : Fin (k+1)) :
    speed L (e ∘ i.succAbove ∘ j.succAbove) ≤ speedSum L e := by
  let f := fun (a : Fin (k+2)) (b : Fin (k+1)) => speed L (e ∘ a.succAbove ∘ b.succAbove)
  exact (Finset.single_le_sum (f:=f i) (fun _ _ => speed_nonneg _ _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f:=fun a => ∑ b, f a b)
      (fun _ _ => Finset.sum_nonneg fun _ _ => speed_nonneg _ _) (Finset.mem_univ i))

theorem flux_bound [NeZero n] (H : Potential F) (hh : 0 < h)
    (hl : LipschitzWith L (gradient F)) (e : Fin (k+2) → E n) {z y : E n}
    (hz : z ∈ noiseBall n) (hs : 0 < s) (hs' : s ≤ 1)
    (hd : DifferentiableAt ℝ (gradient F) y) (hgp : ∀ x, 0 ≤ g x)
    (ha : EnergyAt F α g (mix F h s y z))
    (hm : ‖fderiv ℝ φ y‖ ≤ M) (hp : LipschitzWith P ψ) :
    ‖∑ i : Fin (k+2), (-1:ℝ)^i.val * fderiv ℝ φ y (e i) *
      ∑ j : Fin (k+1), (-1:ℝ)^j.val * fderiv ℝ ψ y ((e ∘ i.succAbove) j) *
        sweep F h s α (e ∘ i.succAbove ∘ j.succAbove) y z‖ ≤
      testBound M P e * envelope F h g (speedSum L e) s y z := by
  unfold testBound
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,mul_assoc]
  refine mul_le_mul (((fderiv ℝ φ y).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hm.trans (le_abs_self _)) (norm_nonneg _))) ?_
    (norm_nonneg _) (by positivity)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  refine mul_le_mul (((fderiv ℝ ψ y).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hp) (norm_nonneg _))) ?_
    (norm_nonneg _) (by positivity)
  refine (sweep_envelope H hh hl _ hz hs hs' hd (hgp _) ha).trans ?_
  have hc := speed_le L e i j
  have ht := H.segmentFactor_nonneg hh hs y z
  have hq := H.charge_nonneg hh y
  unfold envelope cover
  gcongr

end
end Dar.Gibbs.Weighted
