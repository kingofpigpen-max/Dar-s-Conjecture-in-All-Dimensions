module

public import Dar.FormMirrorDensity

@[expose] public section

/-!
# Principal part of the trace under change of coordinates

Freeze the value of the input form at the point of calculation.
The connection and derivatives of the coordinate matrix occur
only in the trace of this frozen field.
-/

open Module Metric Filter TauCeti Set MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {k n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ V)
  {x : V} {F H : V → ℝ} {A : V →L[ℝ] V}

theorem trace_expand (T : V →L[ℝ] Form V (k+1)) (G : V →L[ℝ] V) :
    (∑ i, (T (G (b i))).curryLeft (b i)) =
    ∑ j, (T (b j)).curryLeft (adjoint G (b j)) := by
  have he (j) : (T (b j)).curryLeft (adjoint G (b j)) =
      ∑ i, ⟪b j,G (b i)⟫ • (T (b j)).curryLeft (b i) := by
    simpa only [map_sum,map_smul,adjoint_inner_right,real_inner_comm _ (b j)] using
      congrArg (T (b j)).curryLeft (b.sum_repr' (adjoint G (b j))).symm
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply ContinuousAlternatingMap.ext
  intro z
  have h := congrArg (fun v => T v (Matrix.vecCons (b i) z)) (b.sum_repr' (G (b i))).symm
  simpa only [map_sum,map_smul,ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.curryLeft_apply_apply] using h

variable {D : V → V} {M : V → Form V (k+1) →L[ℝ] Form V (k+1)}
  {a : V → Form V (k+1)}

omit [FiniteDimensional ℝ V] in
theorem covariant_freeze (F : V → ℝ) (hm : DifferentiableAt ℝ M x)
    (hd : DifferentiableAt ℝ D x) (ha : DifferentiableAt ℝ a (D x)) (w : V) :
    covariantLinear F (fun y => M y (a (D y))) x w =
      covariantLinear F (fun y => M y (a (D x))) x w +
        M x (fderiv ℝ a (D x) (fderiv ℝ D x w)) := by
  change covariant (gamma F) (fun y => M y ((a ∘ D) y)) w x =
    covariant (gamma F) (fun y => M y (a (D x))) w x + _
  rw [covariant,covariant,fderiv_clm_apply hm (ha.comp x hd),
    fderiv_clm_apply hm (differentiableAt_const _),fderiv_fun_const,fderiv_comp _ ha hd]
  simp only [_root_.add_apply,comp_apply,Pi.zero_apply,_root_.zero_apply,map_zero,zero_add,Function.comp_apply]
  abel

theorem trace_freeze (F H : V → ℝ) (hm : DifferentiableAt ℝ M x)
    (hd : DifferentiableAt ℝ D x) (ha : DifferentiableAt ℝ a (D x)) :
    metricTrace b F H (fun y => M y (a (D y))) x =
      metricTrace b F H (fun y => M y (a (D x))) x +
        ∑ i, (M x (fderiv ℝ a (D x) (b i))).curryLeft
          (adjoint (tensor F H x).inverse (adjoint (fderiv ℝ D x) (b i))) := by
  have he := trace_expand b ((M x).comp (fderiv ℝ a (D x)))
    ((fderiv ℝ D x).comp (tensor F H x).inverse)
  rw [adjoint_comp] at he
  simp only [comp_apply] at he
  rw [← he,metricTrace,metricTrace,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [covariant_freeze F hm hd ha]
  ext
  rfl

end

end Dar.Forms.Projective
