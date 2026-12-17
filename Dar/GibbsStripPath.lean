module

public import Dar.GibbsStrip
public import TauCeti.Analysis.Calculus.ContDiff.ContinuousAlternatingMap

@[expose] public section

/-!
# The closed form induced by the straight homotopy
-/

open Set MeasureTheory
open scoped ContDiff

namespace Dar.Gibbs

open Competitor

noncomputable section

variable {n k : ℕ}

namespace Strip


variable {Γ Q : E n → E n} (hΓ : ContDiff ℝ ∞ Γ) (hQ : ContDiff ℝ ∞ Q)

def path (Q : E n → E n) (x : D n) := linearPath Q x.1 x.2

include hQ in
theorem smooth_path : ContDiff ℝ ∞ (path Q) := by
  unfold path linearPath
  exact ((contDiff_const.sub contDiff_fst).smul contDiff_snd).add
    (contDiff_fst.smul (hQ.comp contDiff_snd))

include hQ in
theorem time_path (s : ℝ) (y : E n) :
    fderiv ℝ (path Q) (s,y) (1,0) = Q y - y := by
  have h := time_deriv ((smooth_path hQ).differentiable (by simp) (s,y))
  have h' := (((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id' s)).smul_const y).add
    ((hasDerivAt_id' s).smul_const (Q y))
  simpa only [zero_add,neg_smul,one_smul,add_comm,sub_eq_add_neg] using h.unique h'

include hQ in
theorem space_path (s : ℝ) (y v : E n) :
    fderiv ℝ (path Q) (s,y) (0,v) = linearPart Q s y v := by
  have h := space_deriv ((smooth_path hQ).differentiable (by simp) (s,y)) v
  have h' := ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul (1-s)).add
    ((hQ.differentiable (by simp) y).hasFDerivAt.const_smul s)
  exact h.symm.trans (congrArg (fun A : E n →L[ℝ] E n => A v) h'.fderiv)

def induced (Γ Q : E n → E n) (β : E n → E n [⋀^Fin k]→L[ℝ] ℝ) (x : D n) : Form n k :=
  (β ((Γ ∘ path Q) x)).compContinuousLinearMap (fderiv ℝ (Γ ∘ path Q) x)

variable {U : Set (E n)} {β : E n → E n [⋀^Fin k]→L[ℝ] ℝ}
  (hU : IsOpen U) (hβ : ContDiffOn ℝ ∞ β U)

include hΓ hQ hU hβ in
theorem induced_smooth {x : D n} (hx : Γ (path Q x) ∈ U) :
    ContDiffAt ℝ ∞ (induced Γ Q β) x := by
  have hd := (hΓ.comp (smooth_path hQ)).contDiffAt (x := x)
  have h := hβ.contDiffAt (hU.mem_nhds hx)
  exact ((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := ℝ) (E := D n) (F := E n) (G := ℝ) (ι := Fin k) ∞).contDiffAt.comp x
      (hd.fderiv_right (m := ∞) (by simp))).clm_apply (h.comp x hd)

include hΓ hQ hU hβ in
theorem induced_closed (hc : ∀ u ∈ U, extDeriv β u = 0) {x : D n}
    (hx : Γ (path Q x) ∈ U) : extDeriv (induced Γ Q β) x = 0 := by
  have hd := (hΓ.comp (smooth_path hQ)).contDiffAt (x := x)
  have h := hβ.contDiffAt (hU.mem_nhds hx)
  unfold induced
  rw [extDeriv_pullback (f := Γ ∘ path Q) (x := x) (h.differentiableAt (by simp)) hd (by simp),
    Function.comp_apply,hc _ hx]
  ext
  rfl

include hΓ hQ in
theorem induced_apply (β : E n → E n [⋀^Fin k]→L[ℝ] ℝ) (x : D n) (v : Fin k → D n) :
    induced Γ Q β x v = weakPull Γ β (path Q x) (fderiv ℝ (path Q) x ∘ v) := by
  rw [induced,fderiv_comp x (hΓ.differentiable (by simp) _)
    ((smooth_path hQ).differentiable (by simp) _)]
  rfl

include hΓ hQ in
theorem along_frame (β : E n → E n [⋀^Fin (k+1)]→L[ℝ] ℝ) (e : Fin (k+1) → E n)
    (s : ℝ) (y : E n) :
    induced Γ Q β (s,y) (frame e) = weakPull Γ β (linearPath Q s y)
      (linearPart Q s y ∘ e) := by
  rw [induced_apply hΓ hQ]
  exact congrArg (weakPull Γ β (linearPath Q s y)) (funext fun i => space_path hQ s y (e i))

include hΓ hQ in
theorem along_tilt (β : E n → E n [⋀^Fin (k+1)]→L[ℝ] ℝ) (e : Fin (k+1) → E n)
    (s : ℝ) (y : E n) (i : Fin (k+1)) :
    induced Γ Q β (s,y) (tilted e i) = weakPull Γ β (linearPath Q s y)
      (Fin.cons (Q y-y) (linearPart Q s y ∘ e ∘ i.succAbove)) := by
  rw [induced_apply hΓ hQ]
  apply congrArg (weakPull Γ β (linearPath Q s y))
  funext j
  cases j using Fin.cases
  · rw [Function.comp_apply,tilted,Fin.cons_zero,Fin.cons_zero,time_path hQ]
  · rw [Function.comp_apply,tilted,Fin.cons_succ,Fin.cons_succ]
    exact space_path hQ s y _

end Strip

end

end Dar.Gibbs
