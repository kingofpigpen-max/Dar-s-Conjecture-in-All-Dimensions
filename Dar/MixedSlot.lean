module

public import Dar.EllipsoidMixed
public import Dar.MixedAreaBound

@[expose] public section

/-!
# Expansion of the mixed surface area integral

At each step vary one more slot. In degree one less than the
number of slots, precisely one of the original bodies occurs.
-/

open MeasureTheory Metric Set ConvexBody Filter Topology Convex
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary.Ellipsoid
open Competitor

variable {j : ℕ} (K Z : ConvexBody (E (j+1))) {f : U (j+1) → ℝ}

private theorem monomial (r : ℕ) (hr : r ≤ j+1) (c : ℝ) (k : Fin (j+1+1)) :
    interpolate (j+1) (fun t => t^r * c) k = if k.val = r then c else 0 := by
  refine interpolate_eq (fun i => if i = r then c else 0) _ ?_ k
  intro t _
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr (by omega))]
  · simp
  · intro i _ hi
    simp [hi]

private def fill (I : Finset (Fin j)) (Z : ConvexBody (E (j+1)))
    (X : Fin j → ConvexBody (E (j+1))) := fun i => if i ∈ I then Z else X i

private noncomputable def areaSlot (f : U (j+1) → ℝ)
    (X : Fin j → ConvexBody (E (j+1))) := ∫ u, f u ∂mixedSurfaceAreaMeasure X

private noncomputable def slot (K Z : ConvexBody (E (j+1))) (f : U (j+1) → ℝ)
    (X : Fin j → ConvexBody (E (j+1))) (I : Finset (Fin j)) (r : ℕ) (k : Fin (j+1+1)) :=
  interpolate (j+1) (fun t => t^r * areaSlot f (fill I (K + t • Z) X)) k

private theorem fill_insert {I : Finset (Fin j)} {i : Fin j} (hi : i ∉ I)
    (X : Fin j → ConvexBody (E (j+1))) (D : ConvexBody (E (j+1))) :
    fill (insert i I) D X = Function.update (fill I D X) i D := by
  funext l
  by_cases h : l = i <;> simp [fill,h,hi]

private theorem slot_step (hf : Continuous f) (X : Fin j → ConvexBody (E (j+1)))
    {I : Finset (Fin j)} {i : Fin j} (hi : i ∉ I) (r : ℕ) (k : Fin (j+1+1)) :
    slot K Z f X (insert i I) r k =
      slot K Z f (Function.update X i K) I r k +
      slot K Z f (Function.update X i Z) I (r+1) k := by
  unfold slot interpolate
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro l _
  let t := (l.val : ℝ)
  let D := K + t • Z
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have ha (B : ConvexBody (E (j+1))) :
      fill I D (Function.update X i B) = Function.update (fill I D X) i B := by
    funext u
    by_cases h : u = i <;> simp [h,hi,fill]
  have hs := mixedSurfaceAreaMeasure_update_smul (Function.update (fill I D X) i Z) i ht
  rw [Function.update_self,Function.update_idem] at hs
  let μ := mixedSurfaceAreaMeasure (Function.update (fill I D X) i Z)
  have : IsFiniteMeasure (ENNReal.ofReal t • μ) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hfi (ν : Measure (U (j+1))) [IsFiniteMeasure ν] : Integrable f ν :=
    hf.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have he : areaSlot f (fill (insert i I) D X) =
      areaSlot f (fill I D (Function.update X i K)) +
      t * areaSlot f (fill I D (Function.update X i Z)) := by
    unfold areaSlot
    rw [fill_insert hi,ha,ha,show D = K + t • Z from rfl,mixedSurfaceAreaMeasure_update_add,
      hs,integral_add_measure (hfi _) (hfi (ENNReal.ofReal t • μ)),integral_smul_measure,
      ENNReal.toReal_ofReal ht,smul_eq_mul]
  dsimp only [D,t] at he
  simp only [he,pow_succ]
  ring

private theorem top_slot (hf : Continuous f) (I : Finset (Fin j))
    (X : Fin j → ConvexBody (E (j+1))) (r : ℕ) (k : Fin (j+1+1)) (hk : r + I.card ≤ k.val) :
    slot K Z f X I r k = if k.val = r + I.card then areaSlot f (fill I Z X) else 0 := by
  induction I using Finset.induction_on generalizing X r with
  | empty =>
    simp only [Finset.card_empty,add_zero] at hk ⊢
    have e (Y : ConvexBody (E (j+1))) : fill ∅ Y X = X := by funext a; simp [fill]
    simpa only [slot,e] using monomial r (by omega) (areaSlot f X) k
  | @insert i I hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hk ⊢
    rw [slot_step K Z hf X hi,ih _ r (by omega), ih _ (r+1) (by omega),
      ite_eq_right (by omega : ¬ k.val = r + I.card),zero_add,
      show r+1+I.card = r+(I.card+1) by omega]
    have hz : fill I Z (Function.update X i Z) = fill (insert i I) Z X := by
      funext l
      by_cases h : l = i <;> simp [fill,h,hi]
    rw [hz]

private theorem permute (C K : ConvexBody (E (j+1))) (i q : Fin j) :
    mixedSurfaceAreaMeasure (Function.update (fun _ => C) i K) =
      mixedSurfaceAreaMeasure (Function.update (fun _ => C) q K) := by
  rw [← mixedSurfaceAreaMeasure_comp_equiv (Function.update (fun _ => C) q K)
    (Equiv.swap i q)]
  congr 1
  funext k
  have h : Equiv.swap i q k = q ↔ k = i := by
    exact ⟨fun e => (Equiv.swap i q).injective (e.trans (Equiv.swap_apply_left i q).symm),
      fun e => e ▸ Equiv.swap_apply_left i q⟩
  simp [Function.update_apply, h]

private theorem next_slot (hf : Continuous f) (q : Fin j) (I : Finset (Fin j))
    (r : ℕ) (k : Fin (j+1+1)) (hk₀ : k.val ≤ j) (hk : k.val+1 = r + I.card) :
    slot K Z f (fun _ => Z) I r k =
      (I.card : ℝ) * areaSlot f (Function.update (fun _ => Z) q K) := by
  induction I using Finset.induction_on generalizing r with
  | empty =>
    rw [Finset.card_empty,add_zero] at hk
    have e (Y : ConvexBody (E (j+1))) : fill ∅ Y (fun _ => Z) = fun _ => Z := by
      funext a; simp [fill]
    simp only [slot,e,Finset.card_empty,Nat.cast_zero,zero_mul]
    rw [monomial r (by omega),ite_eq_right (by omega)]
  | @insert i I hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hk ⊢
    have he : fill I Z (Function.update (fun _ => Z) i K) =
        Function.update (fun _ => Z) i K := by
      funext a
      by_cases h : a = i <;> simp [h,hi,fill]
    have he' : Function.update (fun _ : Fin j => Z) i Z = fun _ => Z :=
      Function.update_eq_self i (fun _ => Z)
    rw [slot_step K Z hf _ hi,top_slot K Z hf _ _ _ _ (by omega),
      ite_eq_left (by omega),he,he',ih (r+1) (by omega)]
    unfold areaSlot
    rw [permute Z K i q,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]

/-- The degree j−1 coefficient of the area polynomial in dimension j+1. -/
theorem mixed_next (hf : Continuous f) (q : Fin j) :
    mixed K Z f ⟨j-1,by omega⟩ =
      (j : ℝ) * ∫ u, f u ∂mixedSurfaceAreaMeasure (Function.update (fun _ => Z) q K) := by
  have hj := q.isLt
  have e (Y : ConvexBody (E (j+1))) : fill Finset.univ Y (fun _ => Z) = fun _ => Y := by
    funext a; simp [fill]
  simp only [mixed, Nat.add_sub_cancel, areaMeasure_eq_mixedSurfaceAreaMeasure]
  simpa only [slot,e,pow_zero,one_mul,areaSlot,Finset.card_univ,Fintype.card_fin] using
    next_slot K Z hf q Finset.univ 0 ⟨j-1,by omega⟩ (Nat.sub_le _ _) (by simp; omega)

end Dar.Boundary.Ellipsoid
