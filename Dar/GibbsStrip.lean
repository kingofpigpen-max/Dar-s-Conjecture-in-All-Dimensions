module

public import Dar.GibbsHomotopy

@[expose] public section

/-!
# Time and space derivatives of a closed form on a cylinder
-/

open Set MeasureTheory
open scoped ContDiff

namespace Dar.Gibbs

open Competitor

noncomputable section

variable {n k : ℕ}

namespace Strip

abbrev D (n : ℕ) := ℝ × E n

abbrev Form (n d : ℕ) := D n [⋀^Fin d]→L[ℝ] ℝ

variable (e : Fin (k+1) → E n)

def frame : Fin (k+1) → D n := fun i => (0,e i)

def tilted (i : Fin (k+1)) : Fin (k+1) → D n :=
  Fin.cons (1,0) (frame e ∘ i.succAbove)

def extend : Fin (k+2) → D n := Fin.cons (1,0) (frame e)

theorem remove_zero : (0 : Fin (k+2)).removeNth (extend e) = frame e := by
  funext j
  simp [Fin.removeNth,extend]

theorem remove_succ (i : Fin (k+1)) :
    i.succ.removeNth (extend e) = tilted e i := by
  funext j
  cases j using Fin.cases
  · simp [Fin.removeNth,extend,tilted]
  · simp [Fin.removeNth,extend,tilted]

variable {α : D n → Form n (k+1)} {x : D n}

theorem closed (ha : DifferentiableAt ℝ α x) (hc : extDeriv α x = 0) :
    fderiv ℝ (fun z => α z (frame e)) x (1,0) =
      ∑ i : Fin (k+1), (-1:ℝ)^i.val * fderiv ℝ (fun z => α z (tilted e i)) x (0,e i) := by
  have h := extDeriv_apply ha (extend e)
  rw [hc,Fin.sum_univ_succ,remove_zero] at h
  simp only [remove_succ,Fin.val_zero,pow_zero,one_smul,
    Fin.val_succ,pow_succ,mul_neg_one,neg_smul,Finset.sum_neg_distrib,zsmul_eq_mul,
    Int.cast_pow,Int.cast_neg,Int.cast_one] at h
  simp only [extend,Fin.cons_zero,Fin.cons_succ,frame] at h
  exact sub_eq_zero.mp ((sub_eq_add_neg _ _).trans h.symm)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem time_deriv {s : ℝ} {y : E n} {f : D n → V}
    (hd : DifferentiableAt ℝ f (s,y)) :
    HasDerivAt (fun t => f (t,y)) (fderiv ℝ f (s,y) (1,0)) s :=
  hd.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))

theorem space_deriv {s : ℝ} {y : E n} {f : D n → V}
    (hd : DifferentiableAt ℝ f (s,y)) (v : E n) :
    fderiv ℝ (fun z => f (s,z)) y v = fderiv ℝ f (s,y) (0,v) := by
  have h := hd.hasFDerivAt.comp y ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id _))
  exact congrArg (fun A : E n →L[ℝ] V => A v) h.fderiv

theorem eval_smooth (ha : ContDiffAt ℝ ∞ α x) (v : Fin (k+1) → D n) :
    ContDiffAt ℝ ∞ (fun z => α z v) x :=
  (ContinuousAlternatingMap.apply ℝ (D n) ℝ v).contDiff.contDiffAt.comp x ha

end Strip

end

end Dar.Gibbs
