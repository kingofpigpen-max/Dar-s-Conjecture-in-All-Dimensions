module

public import Dar.FormSuperlevel

@[expose] public section

/-!
# The sign of a normal wedge

At a regular point of the level take an outward vector and complete
it to a positive frame by tangent vectors. Evaluation on this single
frame converts the trace inequality for a form into a sign for its
wedge with the level differential.
-/

open Module ContinuousAlternatingMap
open scoped RealInnerProductSpace

namespace Dar.Forms

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ V)
  {L : V →L[ℝ] ℝ} {w : V}

theorem oriented_tangents [NeZero n] (hw : L w ≠ 0) :
    ∃ z : Fin n → V, (∀ i, L (z i) = 0) ∧ 0 < (chartVolume b).curryLeft w z := by
  let S := LinearMap.ker L.toLinearMap
  have hL : L.toLinearMap ≠ 0 := fun h => hw (LinearMap.congr_fun h w)
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hL
  have hb := finrank_eq_card_basis b.toBasis
  have hS : finrank ℝ S = n := by
    rw [hb,Fintype.card_fin] at hd
    exact Nat.succ.inj hd
  let e := finBasisOfFinrankEq ℝ S hS
  let z := S.subtype ∘ e
  have hz (i) : L (z i) = 0 := (e i).property
  have hi : LinearIndependent ℝ z := e.linearIndependent.map' S.subtype S.ker_subtype
  have hs : Submodule.span ℝ (Set.range z) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (e i).property
  have ha : LinearIndependent ℝ (Matrix.vecCons w z : Fin (n+1) → V) :=
    hi.finCons (fun h => hw (hs h))
  have hv : (chartVolume b).curryLeft w z ≠ 0 := by
    rw [curryLeft_apply_apply,chartVolume_apply]
    exact isUnit_iff_ne_zero.mp (b.toBasis.is_basis_iff_det.mp
      ⟨ha,ha.span_eq_top_of_card_eq_finrank' hb.symm⟩)
  rcases lt_or_gt_of_ne hv with h|h
  · refine ⟨Function.update z 0 ((-1 : ℝ) • z 0),?_,?_⟩
    · intro i
      by_cases hi : i = 0 <;> simp [hi,hz]
    · rw [map_update_smul,Function.update_eq_self,neg_one_smul]
      exact neg_pos.mpr h
  exact ⟨z,hz,h⟩

omit [FiniteDimensional ℝ V] in
theorem wedge_tangent (φ : Form V n) {z : Fin n → V} (hz : ∀ i, L (z i) = 0) (w : V) :
    alternatizeUncurryFin (L.smulRight φ) (Matrix.vecCons w z) = L w * φ z := by
  rw [alternatizeUncurryFin_apply,Fin.sum_univ_succ]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_succ,hz,ContinuousLinearMap.smulRight_apply,
    zero_smul,ContinuousAlternatingMap.coe_zero,Pi.zero_apply,smul_zero,Finset.sum_const_zero,add_zero,
    Fin.val_zero,pow_zero,one_smul,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  congr 2

theorem wedge_sign [NeZero n] (hw : L w < 0) {φ : Form V n}
    (h : ∀ z : Fin n → V, (∀ i, L (z i) = 0) → 0 ≤ (chartVolume b).curryLeft w z → φ z ≤ 0) :
    0 ≤ alternatizeUncurryFin (L.smulRight φ) b := by
  obtain ⟨z,hz,ho⟩ := oriented_tangents b hw.ne
  let W := alternatizeUncurryFin (L.smulRight φ)
  have he : W (Matrix.vecCons w z) = W b * (chartVolume b).curryLeft w z := by
    rw [curryLeft_apply_apply,chartVolume_apply]
    exact DFunLike.congr_fun (W.toAlternatingMap.eq_smul_basis_det b.toBasis) _
  apply nonneg_of_mul_nonneg_left _ ho
  rw [← he,wedge_tangent φ hz]
  exact mul_nonneg_of_nonpos_of_nonpos hw.le (h z hz ho.le)

end

end Dar.Forms
