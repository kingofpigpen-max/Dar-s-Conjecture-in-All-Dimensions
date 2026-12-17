module

public import Dar.FormGreenVector

@[expose] public section

/-!
# Green's identity in a normalized frame

Differentiate the signed components of the boundary form along the
parallel frame curves. Codazzi symmetry cancels every derivative of
the metric. Only the exterior derivative of the test form and the
covariant trace of the higher-degree form remain.
-/

open Module Filter TauCeti ContinuousLinearMap
open scoped RealInnerProductSpace Topology

namespace Dar.Forms.Projective

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n k : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ V)
  {F H : V → ℝ} {β : V → Form V k} {α : V → Form V (k+1)} {x : V}

def chartGreen (F H : V → ℝ) (β : V → Form V k) (α : V → Form V (k+1)) (x : V) :
    Form V n :=
  greenForm b (tensor F H x) (β x) (α x) (density (n+1) F x)

theorem chartGreen_regular (hF : ContDiffAt ℝ 1 F x) (hx : F x ≠ 0)
    (hH : ContDiffAt ℝ 3 H x) (hi : (tensor F H x).IsInvertible)
    (hβ : ContDiffAt ℝ 1 β x) (hα : ContDiffAt ℝ 1 α x) :
    ContDiffAt ℝ 1 (chartGreen b F H β α) x := by
  have hM := tensor_regular hF hx hH
  have hv : ContDiffAt ℝ 1 (fun y => greenVector b (tensor F H y) (β y) (α y)) x := by
    unfold greenVector
    apply ContDiffAt.sum
    intro i _
    exact (pair_regular b hM hi (exterior_regular hβ (b i)) hα).smul contDiffAt_const
  have hρ : ContDiffAt ℝ 1 (fun y => (density (n+1) F y)⁻¹) x := by
    simp only [density,inv_inv]
    exact hF.pow _
  exact hρ.smul ((chartVolume b).curryLeft.contDiff.contDiffAt.comp x hv)

theorem green_components (hF : ContinuousAt F x) (hx : F x ≠ 0)
    (i : Fin (n+1)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), signedComponent b F (chartGreen b F H β α) x i t =
      weightedPair b (metricCurve F H x (b i) t)
        (exterior (b i) (valueCurve F β x (b i) t)) (valueCurve F α x (b i) t) := by
  have hA : (transport F x (b i) 0).IsInvertible := by
    rw [transport_zero]
    exact ⟨.refl ℝ V,rfl⟩
  have hf : ContinuousAt (fun t : ℝ => F (x + t • b i)) 0 :=
    hF.comp_of_eq (line x (b i)).continuousAt (by simp)
  filter_upwards [(transport_derivative F x (b i)).continuousAt.eventually hA.eventually_nhds,
    hf.eventually_ne (y := 0) (by simpa using hx)] with t ha ht
  have hr : density (n+1) F (x+t • b i) ≠ 0 := inv_ne_zero (pow_ne_zero _ ht)
  have hm : metricCurve F H x (b i) t = (adjoint (transport F x (b i) t)).comp
      ((tensor F H (x+t • b i)).comp (transport F x (b i) t)) := by
    ext v
    apply ext_inner_right ℝ
    intro w
    rw [metricCurve_inner,comp_apply,adjoint_inner_left,comp_apply,tensor_inner]
  rw [hm]
  exact greenForm_change b (tensor F H (x+t • b i)) (β (x+t • b i))
    (α (x+t • b i)) hr ha i

theorem differential_all (β : V → Form V k) (F : V → ℝ) (x : V) :
    differential b (fun i => covariant (gamma F) β (b i) x) = extDeriv β x := by
  cases k with
  | succ l => exact differential_eq b β F x
  | zero =>
    have hz (v : V) : action 0 (β x) (gamma F x v) = 0 := by
      ext z
      simp [action_apply]
    simp only [covariant,hz,sub_zero,differential]
    exact (alternation b (fderiv ℝ β x)).symm

theorem green_normalized [NeZero n] (hF : ContDiffAt ℝ 1 F x) (hx : F x ≠ 0)
    (hH : ContDiffAt ℝ 3 H x) (hg : ∀ v w, metric F H x v w = ⟪v,w⟫)
    (hβ : ContDiffAt ℝ 1 β x) (hα : ContDiffAt ℝ 1 α x) :
    density (n+1) F x * extDeriv (chartGreen b F H β α) x b =
      alternatingFormInner V k (β x) (cotrace b fun i => covariant (gamma F) α (b i) x) +
      alternatingFormInner V (k+1) (extDeriv β x) (α x) := by
  have hd := hF.differentiableAt (by simp)
  have h := contracted_product_rule b
    (fun i => metricCurve F H x (b i)) (fun i => metricRate F H x (b i))
    (fun i => metricCurve_derivative hd hx hH (b i))
    (fun i => metricCurve_zero hg (b i))
    (fun i j => metricRate_codazzi hd hx hH (b i) (b j))
    (a := fun i => valueCurve F β x (b i)) (d := fun i => valueCurve F α x (b i))
    (fun i => value_derivative F (hβ.differentiableAt (by simp)) (b i))
    (fun i => value_derivative F (hα.differentiableAt (by simp)) (b i))
    (fun i => value_zero F β x (b i)) (fun i => value_zero F α x (b i))
  have hi : tensor F H x = .id ℝ V := by
    ext v
    exact ext_inner_right ℝ fun w => (tensor_inner F H x v w).trans (hg v w)
  have hinv : (tensor F H x).IsInvertible := ⟨.refl ℝ V,hi.symm⟩
  have hω := (chartGreen_regular b hF hx hH hinv hβ hα).differentiableAt (by simp)
  rw [← differential_all b β F]
  simp only [differential,cotrace,map_sum,LinearMap.sum_apply]
  rw [← Finset.sum_add_distrib]
  have he := (trace_extDeriv b hd hx hω).unique
    (h.congr_of_eventuallyEq (show (fun t => ∑ i, signedComponent b F
      (chartGreen b F H β α) x i t) =ᶠ[𝓝 0] _ from by
        filter_upwards [eventually_all.mpr (green_components (H := H) (α := α) (β := β)
          b hF.continuousAt hx)] with t ht
        exact Finset.sum_congr rfl fun i _ => ht i))
  refine he.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [exterior_adjoint]

end

end Dar.Forms.Projective
