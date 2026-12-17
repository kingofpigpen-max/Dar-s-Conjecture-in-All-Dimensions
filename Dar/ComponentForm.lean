module

public import Dar.FacetDensity

@[expose] public section

/-!
# Aleksandrov–Fenchel on two disjoint components

The form Q is the mixed volume with a fixed background, multiplied by
the dimension. To apply the inequality only to actual convex bodies,
balance two positive variations by adding suitable multiples of C.
-/

open MeasureTheory Set Convex
open scoped Pointwise

namespace Dar.Components
open Competitor

variable {j : ℕ} (hj : 1 ≤ j) (C X Y : ConvexBody (E (j+1)))

noncomputable def mixed (X : ConvexBody (E (j+1))) : Measure (U (j+1)) :=
  mixedSurfaceAreaMeasure (Function.update (fun _ : Fin j => C) ⟨0,hj⟩ X)

instance : IsFiniteMeasure (mixed hj C X) := by unfold mixed; infer_instance

noncomputable def Q : ℝ := ∫ u, h X u ∂mixed hj C Y

private def tpl : Fin (j+1) → ConvexBody (E (j+1)) :=
  Function.update (Function.update (fun _ => C) ⟨0,by omega⟩ X) ⟨1,by omega⟩ Y

private theorem Q_eq : Q hj C X Y = (j+1 : ℝ) * ConvexBody.mixedVolume (tpl hj C X Y) := by
  unfold Q h mixed
  rw [integral_innerSupportFun_mixedSurfaceAreaMeasure,ConvexBody.mixedVolume_eq_convex_mixedVolume]
  congr 2
  funext i
  cases i using Fin.cases with
  | zero => simp [tpl,Function.update_apply,Fin.ext_iff]
  | succ i =>
    rw [Fin.cons_succ]
    by_cases hi : i.val = 0 <;> simp [tpl,Function.update_apply,Fin.ext_iff,hi]

theorem Q_nonneg : 0 ≤ Q hj C X Y := by
  rw [Q_eq]
  exact mul_nonneg (by positivity) (ConvexBody.mixedVolume_nonneg _)

theorem Q_symm : Q hj C X Y = Q hj C Y X := by
  let a : Fin (j+1) := ⟨0,by omega⟩
  let b : Fin (j+1) := ⟨1,by omega⟩
  have he : tpl hj C X Y ∘ Equiv.swap a b = tpl hj C Y X := by
    have hab : a ≠ b := by simp [a,b,Fin.ext_iff]
    funext k
    change Function.update (Function.update (fun _ => C) a X) b Y (Equiv.swap a b k) =
      Function.update (Function.update (fun _ => C) a Y) b X k
    by_cases h : k = a
    · subst k; simp [hab]
    by_cases g : k = b
    · subst k; simp [hab]
    rw [Equiv.swap_apply_of_ne_of_ne h g]
    simp [h,g]
  rw [Q_eq,Q_eq,← he,ConvexBody.mixedVolume_comp_perm]

theorem Q_af : Q hj C X X * Q hj C Y Y ≤ Q hj C X Y ^ 2 := by
  rw [Q_eq,Q_eq,Q_eq,mul_mul_mul_comm,← pow_two,mul_pow]
  exact mul_le_mul_of_nonneg_left (ConvexBody.mixedVolume_update_sq_ge_mul
    (show 2 ≤ j+1 by omega) X Y (fun _ => C)) (sq_nonneg _)

private theorem int_h (A : ConvexBody (E (j+1))) (σ : Measure (U (j+1)))
    [IsFiniteMeasure σ] : Integrable (h A) σ :=
  (continuous_innerSupportFun_sphere A).integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact

theorem Q_left (A : ConvexBody (E (j+1))) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Q hj C (a • X + b • Y) A = a * Q hj C X A + b * Q hj C Y A := by
  have he : h (a • X + b • Y) = fun u => a * h X u + b * h Y u := by
    funext u
    rw [h,ConvexBody.innerSupportFun_add,ConvexBody.innerSupportFun_smul ha,
      ConvexBody.innerSupportFun_smul hb]
    rfl
  unfold Q
  rw [he, integral_add ((int_h X _).const_mul a) ((int_h Y _).const_mul b),
    integral_const_mul, integral_const_mul]

theorem Q_right (A : ConvexBody (E (j+1))) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Q hj C A (a • X + b • Y) = a * Q hj C A X + b * Q hj C A Y := by
  rw [Q_symm, Q_left hj C X Y A ha hb, Q_symm hj C X A, Q_symm hj C Y A]

theorem Q_base (hc : (0:E (j+1)) ∈ interior (C : Set _)) :
    mixed hj C C = area C := by
  rw [area, lpSurfaceAreaMeasure_one_eq_areaMeasure (Nat.succ_pos j) C hc,
    ConvexBody.areaMeasure_eq_mixedSurfaceAreaMeasure]
  unfold mixed
  congr 1
  ext i
  simp [Function.update_apply]

private theorem better {a b β : ℝ} (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β)
    (hX : Q hj C X C = a + β * Q hj C C C) (hY : Q hj C Y C = b + β * Q hj C C C)
    (hxx : β * a < Q hj C X X - β * Q hj C C X)
    (hxy : Q hj C X Y - β * Q hj C C Y = β * a) :
    Q hj C (b • X + (a*β) • C) (a • Y + (b*β) • C) <
      Q hj C (b • X + (a*β) • C) (b • X + (a*β) • C) := by
  have ha' := (mul_pos ha hβ).le
  have hb' := (mul_pos hb hβ).le
  rw [Q_left hj C X C _ hb.le ha', Q_left hj C X C _ hb.le ha',
    Q_right hj C Y C X ha.le hb', Q_right hj C Y C C ha.le hb',
    Q_right hj C X C X hb.le ha', Q_right hj C X C C hb.le ha']
  rw [Q_symm hj C C X, hX] at hxx ⊢
  rw [Q_symm hj C C Y, hY] at hxy ⊢
  linarith only [mul_lt_mul_of_pos_left hxx (pow_pos hb 2),
    congrArg (fun t => (a*b)*t) hxy]

/-- The two positive directions supported on disjoint components
would contradict Aleksandrov–Fenchel. No extension of mixed volume
to a vector space of formal differences is required. -/
theorem disjoint_impossible {a b β : ℝ} (ha : 0 < a) (hb : 0 < b) (hβ : 0 < β)
    (hX : Q hj C X C = a + β * Q hj C C C) (hY : Q hj C Y C = b + β * Q hj C C C)
    (hxx : β * a < Q hj C X X - β * Q hj C C X)
    (hyy : β * b < Q hj C Y Y - β * Q hj C C Y)
    (hxy : Q hj C X Y - β * Q hj C C Y = β * a)
    (hyx : Q hj C Y X - β * Q hj C C X = β * b) : False := by
  let A := b • X + (a*β) • C
  let B := a • Y + (b*β) • C
  have hx : Q hj C A B < Q hj C A A := better hj C X Y ha hb hβ hX hY hxx hxy
  have hy : Q hj C B A < Q hj C B B := better hj C Y X hb ha hβ hY hX hyy hyx
  rw [Q_symm hj C B A] at hy
  have hn := Q_nonneg hj C A B
  have hlt := (mul_le_mul_of_nonneg_left hy.le hn).trans_lt
    (mul_lt_mul_of_pos_right hx (hn.trans_lt hy))
  rw [← pow_two] at hlt
  exact (Q_af hj C A B).not_gt hlt

end Dar.Components
