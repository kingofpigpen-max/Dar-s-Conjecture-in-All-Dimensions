module

public import Dar.GibbsAmbient

@[expose] public section

/-!
# Inserting the differential of the radial variable

A shear in the direction of the first vector does not change a blade.
Choosing the shear so that the remaining vectors annihilate the first
one-form leaves a single term in its exterior product.
-/

open Set MeasureTheory Filter Module TauCeti exteriorPower
open scoped RealInnerProductSpace

namespace Dar.Gibbs
open Competitor Boundary

noncomputable section

variable {n k : ℕ}

def insertOne (d : E n →L[ℝ] ℝ) (v : Blade n k) : Blade n (k+1) :=
  (alternatingFormEquiv (E n) (k+1)).symm
    (ContinuousAlternatingMap.alternatizeUncurryFin (d.smulRight (alternatingFormEquiv (E n) k v)))

theorem formVector_apply (v : Blade n k) (e : Fin k → E n) :
    alternatingFormEquiv (E n) k v e = ⟪v,ιMulti ℝ k e⟫ := by
  simpa only [LinearEquiv.symm_apply_apply] using
    (inner_alternatingFormEquiv_symm_ιMulti (alternatingFormEquiv (E n) k v) e).symm

theorem insertOne_apply (d : E n →L[ℝ] ℝ) (v : Blade n k) (e : Fin (k+1) → E n) :
    ⟪insertOne d v,ιMulti ℝ (k+1) e⟫ = ∑ i : Fin (k+1), (-1:ℝ)^i.val *
      d (e i) * ⟪v,ιMulti ℝ k (e ∘ i.succAbove)⟫ := by
  rw [insertOne,inner_alternatingFormEquiv_symm_ιMulti,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousLinearMap.smulRight_apply,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,formVector_apply,mul_assoc]
  rfl

theorem insertOne_continuous :
    Continuous (fun p : (E n →L[ℝ] ℝ) × Blade n k => insertOne p.1 p.2) := by
  have he := (alternatingFormEquiv (E n) k).toLinearMap.continuous_of_finiteDimensional
  have hf := (alternatingFormEquiv (E n) (k+1)).symm.toLinearMap.continuous_of_finiteDimensional
  have h : Continuous (fun p : (E n →L[ℝ] ℝ) × Blade n k =>
      p.1.smulRight (alternatingFormEquiv (E n) k p.2)) :=
    isBoundedBilinearMap_smulRight.continuous.comp (continuous_fst.prodMk (he.comp continuous_snd))
  exact hf.comp ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (E n) ℝ).continuous.comp h)

theorem insertOne_linear (d : E n →L[ℝ] ℝ) (v w : Blade n k) :
    insertOne d (v-w) = insertOne d v - insertOne d w := by
  unfold insertOne
  rw [← map_sub,map_sub (alternatingFormEquiv (E n) k)]
  apply congrArg (alternatingFormEquiv (E n) (k+1)).symm
  let M := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (E n) ℝ (n := k)
  let L : Form n k →L[ℝ] E n →L[ℝ] Form n k := ContinuousLinearMap.smulRightL ℝ (E n) (Form n k) d
  exact ((M.comp L).map_sub ((alternatingFormEquiv (E n) k) v) ((alternatingFormEquiv (E n) k) w))

theorem cons_shear (x : E n) (e : Fin k → E n) (b : Fin k → ℝ) :
    ιMulti ℝ (k+1) (Fin.cons x (fun i => e i - b i • x)) = ιMulti ℝ (k+1) (Fin.cons x e) := by
  let w : Finset (Fin k) → Fin (k+1) → E n := fun s => Fin.cons x (fun i => if i ∈ s then e i-b i • x else e i)
  have he (s : Finset (Fin k)) : ιMulti ℝ (k+1) (w s) = ιMulti ℝ (k+1) (Fin.cons x e) := by
    induction s using Finset.induction_on with
    | empty => simp [w]
    | @insert i s hi ih =>
      have hi' : w s i.succ = e i := by simp [w,hi]
      have hx : w s 0 = x := by simp [w]
      have hw : w (Insert.insert i s) =
          Function.update (w s) i.succ (w s i.succ - b i • w s 0) := by
        funext j
        cases j using Fin.cases with
        | zero => rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]; simp [w]
        | succ j =>
          by_cases h : j = i
          · subst j; rw [Function.update_self,hi',hx]; simp [w]
          · simp [w,h]
      rw [hw,AlternatingMap.map_update_sub,AlternatingMap.map_update_smul,
        AlternatingMap.map_update_self _ _ (Fin.succ_ne_zero i),smul_zero,sub_zero,
        Function.update_eq_self,ih]
  simpa only [w,Finset.mem_univ,ite_true] using he Finset.univ

theorem insertOne_shear (d : E n →L[ℝ] ℝ) (v : Blade n k) (x : E n) (e : Fin k → E n)
    (b : Fin k → ℝ) (hb : ∀ i, d (e i - b i • x) = 0) :
    ⟪insertOne d v,prepend n k x (ιMulti ℝ k e)⟫ =
      d x * ⟪v,ιMulti ℝ k (fun i => e i - b i • x)⟫ := by
  rw [prepend_apply,← cons_shear x e b,insertOne_apply,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero,
    Fin.cons_succ,hb,mul_zero,zero_mul,Finset.sum_const_zero,add_zero]
  rfl

end
end Dar.Gibbs
