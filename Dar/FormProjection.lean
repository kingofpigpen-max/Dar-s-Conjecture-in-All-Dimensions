module

public import Dar.FormMinimum
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

/-!
# A weak minimizing representative

In one reference Hilbert space the exact perturbations form a subspace
`S`. Write the varying norm as the reference norm after an invertible
operator `L t`. The minimum on the completed affine space is the
infimum over the original perturbations. Orthogonality is needed only
against elements of the original space.
-/

open Set Bundle TauCeti
open scoped RealInnerProductSpace Manifold ContDiff Topology

namespace Dar.Forms

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (S : Submodule ℝ H) (u : H) (L : ℝ → H ≃L[ℝ] H)

def metricEnergy (t : ℝ) (a : S) : ℝ := ‖L t (u + a.val)‖ ^ 2

/-- Passing to the weak class does not change the infimum. -/
theorem closure_leastEnergy :
    leastEnergy (metricEnergy S.topologicalClosure u L) =
    leastEnergy (metricEnergy S u L) := by
  funext t
  have hb (T : Submodule ℝ H) : BddBelow (range (metricEnergy T u L t)) :=
    ⟨0,forall_mem_range.mpr fun _ => sq_nonneg _⟩
  apply le_antisymm
  · apply le_csInf (range_nonempty _)
    rintro _ ⟨a,rfl⟩
    exact csInf_le (hb _) (mem_range_self (⟨a.val,S.le_topologicalClosure a.prop⟩ :
      S.topologicalClosure))
  · have h : closure (S : Set H) ⊆
        {x : H | leastEnergy (metricEnergy S u L) t ≤ ‖L t (u + x)‖ ^ 2} := by
      refine closure_minimal ?_ (isClosed_le continuous_const (by fun_prop))
      intro x hx
      exact csInf_le (hb S) (mem_range_self (⟨x,hx⟩ : S))
    apply le_csInf (range_nonempty _)
    rintro _ ⟨a,rfl⟩
    exact h a.prop

variable [CompleteSpace H]

/-- Hilbert projection gives a weakly coclosed representative. -/
theorem weak_minimum (t : ℝ) :
    ∃ a : S.topologicalClosure,
      (∀ d, metricEnergy S.topologicalClosure u L t a ≤
        metricEnergy S.topologicalClosure u L t d) ∧
      ∀ d ∈ S, ⟪L t (u + a.val),L t d⟫ = 0 := by
  let T := S.topologicalClosure.map (L t).toLinearEquiv.toLinearMap
  have hc : IsClosed (T : Set H) :=
    (L t).toHomeomorph.isClosedMap _ S.isClosed_topologicalClosure
  obtain ⟨v,hv,he⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨0,T.zero_mem⟩ hc.isComplete T.convex (-L t u)
  have ho := (T.norm_eq_iInf_iff_real_inner_eq_zero hv).mp he
  change ∃ a ∈ S.topologicalClosure, L t a = v at hv
  obtain ⟨a,ha,rfl⟩ := hv
  refine ⟨⟨a,ha⟩,?_,?_⟩
  · intro d
    have h : ‖-L t u - L t a‖ ≤ ‖-L t u - L t d.val‖ := by
      rw [he]
      exact ciInf_le (f := fun w : T => ‖-L t u - w.val‖)
        ⟨0,forall_mem_range.mpr fun _ => norm_nonneg _⟩ ⟨L t d.val,d.val,d.prop,rfl⟩
    simp only [sub_eq_add_neg,← neg_add,norm_neg] at h
    unfold metricEnergy
    rw [map_add,map_add]
    exact pow_le_pow_left₀ (norm_nonneg _) h _
  · intro d hd
    simpa only [sub_eq_add_neg,← neg_add,inner_neg_left,neg_eq_zero,map_add] using
      ho (L t d) ⟨d,S.le_topologicalClosure hd,rfl⟩

/-- A continuously differentiable family on a neighborhood of the
closed segment gives the comparison uniformly in the representative. -/
theorem metric_comparison
    (hL : ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 1 (fun s => (L s).toContinuousLinearMap) t) :
    UniformComparison (metricEnergy S u L) := by
  have hd : ContDiffOn ℝ 1 (fun s => (L s).toContinuousLinearMap) (Icc (0 : ℝ) 1) :=
    fun t ht => (hL t ht).contDiffWithinAt
  obtain ⟨K,hK⟩ := hd.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hi : ContinuousOn (fun s => (L s).symm.toContinuousLinearMap) (Icc (0 : ℝ) 1) := by
    intro t ht
    have hinv : (L t).toContinuousLinearMap.IsInvertible := ⟨L t,rfl⟩
    simpa only [ContinuousLinearMap.inverse_equiv] using
      (((hL t ht).differentiableAt one_ne_zero).hasDerivAt.clm_inverse_of_completeSpace
        hinv).continuousAt.continuousWithinAt (s := Icc (0 : ℝ) 1)
  obtain ⟨R,hR,hb⟩ := (isCompact_Icc.image_of_continuousOn hi).isBounded.exists_pos_norm_le
  let A := (K : ℝ) * R
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨2 * A + A^2,by positivity,?_⟩
  intro s hs t ht a
  let v := u + a.val
  have hle : ‖v‖ ≤ R * ‖L t v‖ := by
    calc
      _ = ‖(L t).symm (L t v)‖ := by rw [ContinuousLinearEquiv.symm_apply_apply]
      _ ≤ _ := ((L t).symm.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hb _ (mem_image_of_mem _ ht)) (norm_nonneg _))
  have hdiff : ‖L s v - L t v‖ ≤ (K : ℝ) * |s - t| * ‖v‖ := by
    have h := hK.dist_le_mul s hs t ht
    rw [dist_eq_norm,Real.dist_eq] at h
    exact (((L s).toContinuousLinearMap - (L t).toContinuousLinearMap).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have h : ‖L s v‖ ≤ (1 + A * |s - t|) * ‖L t v‖ := by
    calc
      _ ≤ ‖L s v - L t v‖ + ‖L t v‖ := norm_le_norm_sub_add _ _
      _ ≤ (K : ℝ) * |s - t| * (R * ‖L t v‖) + ‖L t v‖ :=
        add_le_add_left (hdiff.trans (mul_le_mul_of_nonneg_left hle (by positivity))) _
      _ = _ := by unfold A; ring
  have hst : |s-t| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hs.2,ht.1],by linarith [ht.2,hs.1]⟩
  have hsq : |s-t| ^ 2 ≤ |s-t| := by nlinarith [abs_nonneg (s-t)]
  have h' : (1 + A * |s - t|) ^ 2 ≤ 1 + (2 * A + A^2) * |s - t| := by
    nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg A)]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right h' (sq_nonneg _)

omit [CompleteSpace H] in
theorem metricEnergy_derivative (t : ℝ) (a : S)
    (hL : ContDiffAt ℝ 1 (fun s => (L s).toContinuousLinearMap) t) :
    HasDerivAt (fun s => metricEnergy S u L s a)
      (2 * ⟪L t (u + a.val),deriv (fun s => (L s).toContinuousLinearMap) t (u + a.val)⟫) t := by
  simpa only [metricEnergy,map_zero,add_zero] using!
    (((hL.differentiableAt one_ne_zero).hasDerivAt).clm_apply
      (hasDerivAt_const t (u + a.val))).norm_sq

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n+1)) ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- It suffices to approximate the first variation at weakly coclosed
representatives. Neither smooth attainment nor continuity of the
choice of representative is required. -/
theorem antitone_of_projected_flux
    (o : TauCeti.Manifold.Orientation (𝓡∂ (n+1)) M (Fin (n+1))) (k : ℕ)
    (hL : ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 1 (fun s => (L s).toContinuousLinearMap) t)
    (hflux : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : S.topologicalClosure,
      (∀ d ∈ S, ⟪L t (u + a.val),L t d⟫ = 0) →
        Nonempty (FluxLimit o k
          (2 * ⟪L t (u + a.val),deriv (fun s => (L s).toContinuousLinearMap) t (u + a.val)⟫))) :
    AntitoneOn (leastEnergy (metricEnergy S u L)) (Icc 0 1) := by
  rw [← closure_leastEnergy]
  refine antitone_of_flux _ o k (metric_comparison _ _ _ hL) fun t ht => ?_
  obtain ⟨a,ha,ho⟩ := weak_minimum S u L t
  exact ⟨a,ha,_,metricEnergy_derivative _ _ _ t a (hL t ht),hflux t ht a ho⟩

end

end Dar.Forms
