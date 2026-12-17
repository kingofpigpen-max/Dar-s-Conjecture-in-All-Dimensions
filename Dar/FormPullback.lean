module

public import Dar.FormChart

@[expose] public section

/-!
# Pullback of the weighted pairing

The adjoint of pullback in the Gram pairing is pullback by the
adjoint. Applied to a simultaneous change of frame of the metric and
both forms, this leaves just the square of the determinant.
-/

open Module TauCeti ContinuousLinearMap exteriorPower
open scoped RealInnerProductSpace

namespace Dar.Forms

noncomputable section

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {k : ℕ}

theorem gram_pullback (A : V →L[ℝ] V) (α β : Form V k) :
    alternatingFormInner V k (α.compContinuousLinearMap A) β =
      alternatingFormInner V k α (β.compContinuousLinearMap (adjoint A)) := by
  let E := (alternatingFormEquiv V k).toLinearMap
  let P : Form V k →ₗ[ℝ] Form V k :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (adjoint A)).toLinearMap
  have h :
      (alternatingFormInner V k (α.compContinuousLinearMap A)).comp E =
      (alternatingFormInner V k α).comp (P.comp E) := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun z => ?_)
    have hz : P (E (ιMulti ℝ k z)) = E (ιMulti ℝ k (A ∘ z)) := by
      ext w
      change alternatingFormEquiv V k (ιMulti ℝ k z) (adjoint A ∘ w) =
        alternatingFormEquiv V k (ιMulti ℝ k (A ∘ z)) w
      simp only [alternatingFormEquiv_ιMulti_apply,Function.comp_apply,adjoint_inner_right]
    change alternatingFormInner V k (α.compContinuousLinearMap A) (E (ιMulti ℝ k z)) =
      alternatingFormInner V k α (P (E (ιMulti ℝ k z)))
    rw [hz]
    simp only [E,LinearEquiv.coe_coe,alternatingFormInner_apply,
      LinearEquiv.symm_apply_apply,inner_alternatingFormEquiv_symm_ιMulti]
    rfl
  obtain ⟨y,rfl⟩ := (alternatingFormEquiv V k).surjective β
  exact LinearMap.congr_fun h y

theorem exterior_pullback (A : V →L[ℝ] V) (v : V) (α : Form V k) :
    (exterior v α).compContinuousLinearMap A =
      exterior (adjoint A v) (α.compContinuousLinearMap A) := by
  let f (u : V) := ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (innerSL ℝ u)
  have hf : f (adjoint A v) = (f v).compContinuousLinearMap A := by
    ext w
    exact adjoint_inner_left A (w 0) v
  ext z
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,exterior_apply,exterior_apply]
  change (f v).wedge α _ = (f (adjoint A v)).wedge (α.compContinuousLinearMap A) _
  rw [hf,ContinuousAlternatingMap.wedge_compContinuousLinearMap]
  rfl

variable [Fintype ι] (b : OrthonormalBasis ι ℝ V)

omit [FiniteDimensional ℝ V] in
theorem components_comp (A B : V →L[ℝ] V) :
    components b (A.comp B) = components b A * components b B := by
  ext i j
  simp only [components,Matrix.mul_apply,comp_apply]
  nth_rw 1 [← b.sum_repr' (B (b j))]
  simp only [map_sum,inner_sum,map_smul,real_inner_smul_right,mul_comm]

theorem components_adjoint (A : V →L[ℝ] V) :
    components b (adjoint A) = (components b A).transpose := by
  ext i j
  simp [components,adjoint_inner_right,real_inner_comm]

theorem invertible_adjoint {A : V →L[ℝ] V} (ha : A.IsInvertible) :
    (adjoint A).IsInvertible := by
  apply IsInvertible.of_inverse (g := adjoint A.inverse)
  · rw [← adjoint_comp,ha.inverse_comp_self,adjoint_id]
  · rw [← adjoint_comp,ha.self_comp_inverse,adjoint_id]

theorem inverse_adjoint {A : V →L[ℝ] V} (ha : A.IsInvertible) :
    (adjoint A).inverse = adjoint A.inverse := by
  apply inverse_eq
  · rw [← adjoint_comp,ha.inverse_comp_self,adjoint_id]
  · rw [← adjoint_comp,ha.self_comp_inverse,adjoint_id]

variable [DecidableEq ι]

theorem weightedPair_pullback {A : V →L[ℝ] V} (ha : A.IsInvertible)
    (M : V →L[ℝ] V) (α β : Form V k) :
    weightedPair b ((adjoint A).comp (M.comp A))
      (α.compContinuousLinearMap A) (β.compContinuousLinearMap A) =
    (components b A).det ^ 2 * weightedPair b M α β := by
  have he : (α.compContinuousLinearMap A).compContinuousLinearMap
      ((adjoint A).comp (M.comp A)).inverse =
      (α.compContinuousLinearMap M.inverse).compContinuousLinearMap (adjoint A).inverse := by
    ext v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      (invertible_adjoint ha).inverse_comp_of_left,ha.inverse_comp_of_right]
    congr 1
    funext i
    simp [ha.self_apply_inverse]
  have hb : (β.compContinuousLinearMap A).compContinuousLinearMap
      (adjoint (adjoint A).inverse) = β := by
    rw [inverse_adjoint ha,adjoint_adjoint]
    ext v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    simp [ha.self_apply_inverse]
  rw [weightedPair,weightedPair,he,gram_pullback,hb,components_comp,components_comp,
    components_adjoint,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  ring

end

end Dar.Forms
