module

public import Dar.PrekopaNakano

@[expose] public section

/-!
# Stability of the block curvature condition under integration

The fiber interval need not have differentiable endpoints. All the
partial derivatives are taken before restricting to the fiber. Their
zero extensions are continuous, as is the integrand.
-/

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace Dar.Prekopa

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {g : ℝ → Operator E} {D : ℝ → First X E} {H : ℝ → Second X E} {a b : ℝ}

private theorem supported {F : Type*} [NormedAddCommGroup F] {f : ℝ → F}
    (hc : Continuous f) (hz : ∀ t, t ∉ Ioo a b → f t = 0) : Integrable f := by
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (K := Icc a b) ?_)
  intro x hx
  exact Ioo_subset_Icc_self (Classical.byContradiction fun h => hx (hz x h))

private theorem eval_int {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → U →L[ℝ] V}
    (h : Integrable f) (x : U) : Integrable (fun t => f t x) :=
  (ContinuousLinearMap.apply ℝ V x).integrable_comp h

private theorem inner_integral (hi : Integrable g) (x y : E) :
    ⟪(∫ t, g t) x,y⟫ = ∫ t, ⟪g t x,y⟫ := by
  rw [ContinuousLinearMap.integral_apply hi]
  simp_rw [real_inner_comm y]
  exact (integral_inner (eval_int hi x) y).symm

private theorem symm_integral (hi : Integrable g)
    (hs : ∀ t, (g t).toLinearMap.IsSymmetric) : (∫ t, g t).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪(∫ t, g t) x,y⟫ = ⟪x,(∫ t, g t) y⟫
  rw [real_inner_comm _ x,inner_integral hi,inner_integral hi]
  exact integral_congr_ae (Eventually.of_forall fun t => (hs t x y).trans (real_inner_comm _ _))

omit [FiniteDimensional ℝ E] in
private theorem integral_first (hi : ∀ d, Integrable (fun t => D t d)) {m : ℕ} (d : Fin m → X) (v : Fin m → E) :
    (∑ i, (∫ t, D t (d i)) (v i)) = ∫ t, ∑ i, D t (d i) (v i) := by
  rw [integral_finsetSum _ (fun i _ => eval_int (hi (d i)) (v i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousLinearMap.integral_apply (hi (d i))]

private theorem integral_second (hi : ∀ d e, Integrable (fun t => H t d e)) {m : ℕ} (d : Fin m → X) (v : Fin m → E) :
    (∑ i, ∑ j, ⟪(∫ t, H t (d i) (d j)) (v j),v i⟫) =
      ∫ t, ∑ i, ∑ j, ⟪H t (d i) (d j) (v j),v i⟫ := by
  have hh (i j) : Integrable (fun t => ⟪H t (d i) (d j) (v j),v i⟫) :=
    (eval_int (hi (d i) (d j)) (v j)).inner_const (v i)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hh i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hh i j)]
  apply Finset.sum_congr rfl
  intro j _
  exact inner_integral (hi (d i) (d j)) _ _

theorem nakano_integral (hab : a < b) (e : X)
    (hg : Continuous g) (hd : ∀ d, Continuous (fun t => D t d))
    (hh : ∀ d e, Continuous (fun t => H t d e))
    (hn : ∀ t ∈ Ioo a b, Nakano (g t) (D t) (H t))
    (hder : ∀ t ∈ Ioo a b, HasDerivAt g (D t e) t ∧ ∀ d, HasDerivAt (fun y => D y d) (H t e d) t)
    (hz : ∀ t, t ∉ Ioo a b → g t = 0 ∧ D t = 0 ∧ H t = 0) :
    Nakano (∫ t, g t) (fun d => ∫ t, D t d) (fun d e => ∫ t, H t d e) := by
  have hgi := supported (f := g) hg (fun t ht => (hz t ht).1)
  have hdi d := supported (hd d) (a := a) (b := b) (fun t ht => by rw [(hz t ht).2.1]; rfl)
  have hhi d e := supported (hh d e) (a := a) (b := b) (fun t ht => by rw [(hz t ht).2.2]; rfl)
  have hp : Definite (∫ t, g t) := by
    have hs : Function.support g ⊆ Ioc a b := fun x hx => Ioo_subset_Ioc_self
      (Classical.byContradiction fun hy => hx (hz x hy).1)
    rw [← intervalIntegral.integral_eq_integral_of_support_subset hs]
    exact definite_integral hab hg (fun _ ht => (hn _ ht).definite)
  refine ⟨?_,hp,?_,?_,?_⟩
  · refine (ContinuousLinearMap.isPositive_iff _).mpr ⟨symm_integral hgi ?_,?_⟩
    · intro t
      by_cases ht : t ∈ Ioo a b
      · exact (hn t ht).positive.isSymmetric
      rw [(hz t ht).1]
      exact LinearMap.IsSymmetric.zero
    · intro x
      by_cases hx : x = 0
      · simp [hx]
      exact (hp _ hx).le
  · intro d
    apply symm_integral (hdi d)
    intro t
    by_cases ht : t ∈ Ioo a b
    · exact (hn t ht).symm d
    rw [(hz t ht).2.1]
    exact LinearMap.IsSymmetric.zero
  · intro d e x y
    rw [inner_integral (hhi d e),inner_integral (hhi e d)]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ Ioo a b
    · exact (hn t ht).flip d e x y
    simp [(hz t ht).2.2]
  · intro m d v z he
    rw [integral_first (D := D) hdi] at he
    rw [integral_second (H := H) hhi]
    have hv : Continuous (fun t => ∑ i, D t (d i) (v i)) := by fun_prop (disch := first | exact hd _ | exact hh _ _)
    have hr : Continuous (fun t => ∑ i, ∑ j, ⟪H t (d i) (d j) (v j),v i⟫) := by fun_prop (disch := first | exact hd _ | exact hh _ _)
    exact (slice_estimate hab hg hv hr
      (fun t ht => along_of_nakano (hn t ht) (hder t ht).1 (hder t ht).2 d v)
      (fun t ht => by simp [(hz t ht).1,(hz t ht).2.1,(hz t ht).2.2])).2 z he

end Dar.Prekopa
