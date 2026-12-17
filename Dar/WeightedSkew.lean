module

public import Dar.PathFormula
public import Mathlib.Data.Fin.Parity

@[expose] public section

/-!
# Interchanging the first two variables in an alternating sum

The Hessian of a scalar weight makes no contribution after
alternation. This also determines the sign of the remaining term.
-/

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff NNReal

namespace Dar.Gibbs
open Competitor

noncomputable section

namespace Weighted

variable {n k : ℕ}

def swapIndex (k : ℕ) : Equiv.Perm (Fin (k+2) × Fin (k+1)) where
  toFun p := (p.1.succAbove p.2,p.2.predAbove p.1)
  invFun p := (p.1.succAbove p.2,p.2.predAbove p.1)
  left_inv := fun p => Prod.ext (Fin.succAbove_succAbove_predAbove p.1 p.2)
    (Fin.predAbove_predAbove_succAbove p.1 p.2)
  right_inv := fun p => Prod.ext (Fin.succAbove_succAbove_predAbove p.1 p.2)
    (Fin.predAbove_predAbove_succAbove p.1 p.2)

def skew (e : Fin (k+2) → E n) (F : E n → E n → (Fin k → E n) → ℝ) :=
  ∑ i : Fin (k+2), ∑ j : Fin (k+1), (-1:ℝ)^(i.val+j.val) *
    F (e i) (e (i.succAbove j)) (e ∘ i.succAbove ∘ j.succAbove)

theorem skew_swap (e : Fin (k+2) → E n) (F : E n → E n → (Fin k → E n) → ℝ) :
    skew e (fun x y => F y x) = -skew e F := by
  rw [skew,skew,← Fintype.sum_prod_type',← Fintype.sum_prod_type',← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (swapIndex k) _ _ ?_
  rintro ⟨i,j⟩
  have he : (i.succAbove j).succAbove ∘ (j.predAbove i).succAbove =
      i.succAbove ∘ j.succAbove := funext (Fin.succAbove_succAbove_succAbove_predAbove i j)
  simp only [swapIndex,Equiv.coe_fn_mk,Fin.succAbove_succAbove_predAbove,he,
    Fin.neg_one_pow_succAbove_add_predAbove,neg_mul,neg_neg]

def test (φ ψ : E n → ℝ) (v : E n) (x : E n) := φ x * fderiv ℝ ψ x v

variable {φ ψ : E n → ℝ}

theorem test_smooth (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (v : E n) :
    ContDiff ℝ ∞ (test φ ψ v) :=
  hφ.mul ((hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)

theorem test_support (φ ψ : E n → ℝ) (v : E n) : tsupport (test φ ψ v) ⊆ tsupport φ :=
  tsupport_mul_subset_left

theorem test_deriv (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (v w x : E n) :
    fderiv ℝ (test φ ψ v) x w = fderiv ℝ φ x w * fderiv ℝ ψ x v +
      φ x * fderiv ℝ (fderiv ℝ ψ) x w v := by
  have hd := (hψ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  let T := ContinuousLinearMap.apply ℝ ℝ v
  have h := (hφ.differentiable (by simp) x).hasFDerivAt.mul
    (T.hasFDerivAt.comp x hd.hasFDerivAt)
  rw [show fderiv ℝ (test φ ψ v) x = _ from h.fderiv]
  simp [T,mul_comm,add_comm]

theorem skew_deriv (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (x : E n)
    (e : Fin (k+2) → E n) (m : (Fin k → E n) → ℝ) :
    (∑ i : Fin (k+2), (-1:ℝ)^i.val * ∑ j : Fin (k+1), (-1:ℝ)^j.val *
        fderiv ℝ (test φ ψ (e i)) x (e (i.succAbove j)) * m (e ∘ i.succAbove ∘ j.succAbove)) =
    -(∑ i : Fin (k+2), (-1:ℝ)^i.val * fderiv ℝ φ x (e i) * ∑ j : Fin (k+1), (-1:ℝ)^j.val *
        fderiv ℝ ψ x (e (i.succAbove j)) * m (e ∘ i.succAbove ∘ j.succAbove)) := by
  let F (u v : E n) (w : Fin k → E n) := fderiv ℝ φ x u * fderiv ℝ ψ x v * m w
  let H (u v : E n) (w : Fin k → E n) := φ x * fderiv ℝ (fderiv ℝ ψ) x v u * m w
  have hs : (fun u v => H v u) = H := by
    funext u v w
    unfold H
    rw [hψ.contDiffAt.isSymmSndFDerivAt (by simp) u v]
  have hh := skew_swap e H
  rw [hs] at hh
  have hz : skew e H = 0 := by linarith
  calc
    _ = skew e (fun u v => F v u) + skew e H := by
      simp only [skew,Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [test_deriv hφ hψ,pow_add]
      unfold H F
      ring
    _ = -skew e F := by rw [hz,add_zero,skew_swap]
    _ = _ := by
      simp only [skew,Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]
      unfold F
      ring

end Weighted

end

end Dar.Gibbs
