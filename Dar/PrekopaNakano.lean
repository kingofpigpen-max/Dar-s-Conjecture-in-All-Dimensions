module

public import Dar.PrekopaOpen

@[expose] public section

/-!
# The block curvature condition

We test a two-jet on a finite family of parameter directions and
vectors. Repetitions of directions are allowed. Appending the fiber
direction recovers the one-dimensional inequality used for integration.
-/

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace Dar.Prekopa

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Operator (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E →L[ℝ] E
abbrev First (X E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] := X → Operator E
abbrev Second (X E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] := X → First X E

structure Nakano (A : Operator E) (D : First X E) (H : Second X E) : Prop where
  positive : A.IsPositive
  definite : Definite A
  symm : ∀ d, (D d).toLinearMap.IsSymmetric
  flip : ∀ d e x y, ⟪H d e x,y⟫ = ⟪H e d y,x⟫
  bound : ∀ (m : ℕ) (d : Fin m → X) (v : Fin m → E) (z : E),
    A z = ∑ i, D (d i) (v i) →
    (∑ i, ∑ j, ⟪H (d i) (d j) (v j),v i⟫) ≤ ⟪A z,z⟫

namespace Nakano

variable {A : Operator E} {D : First X E} {H : Second X E} (h : Nakano A D H)
  {m : ℕ} (d : Fin m → X) (v : Fin m → E)
include h

theorem one (e : X) (x z : E) (he : A z = D e x) : ⟪H e e x,x⟫ ≤ ⟪A z,z⟫ := by
  simpa using h.bound 1 (fun _ => e) (fun _ => x) z (by simpa using he)

theorem append (e : X) (u z : E) (he : A z = (∑ i, D (d i) (v i)) + D e u) :
    (∑ i, ∑ j, ⟪H (d i) (d j) (v j),v i⟫) +
      2*⟪∑ i, H e (d i) (v i),u⟫ + ⟪H e e u,u⟫ ≤ ⟪A z,z⟫ := by
  have hm := h.bound (m+1) (Fin.cons e d) (Fin.cons u v) z (by
    simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,add_comm] using he)
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Finset.sum_add_distrib] at hm
  simp_rw [fun i => h.flip (d i) e u (v i)] at hm
  rw [sum_inner]
  linarith only [hm]

end Nakano

variable {g : ℝ → Operator E} {D : ℝ → First X E} {H : ℝ → Second X E}

theorem along_of_nakano {t : ℝ} {e : X} (hn : Nakano (g t) (D t) (H t))
    (hg : HasDerivAt g (D t e) t) (hd : ∀ d, HasDerivAt (fun y => D y d) (H t e d) t)
    {m : ℕ} (d : Fin m → X) (v : Fin m → E) :
    Along g (fun y => D y e) (fun y => H y e e)
      (fun y => ∑ i, D y (d i) (v i)) (fun y => ∑ i, H y e (d i) (v i))
      (fun y => ∑ i, ∑ j, ⟪H y (d i) (d j) (v j),v i⟫) t := by
  refine ⟨hn.positive,hn.definite,hn.symm _,hg,hd e,?_,hn.append d v e⟩
  · apply HasDerivAt.fun_sum
    intro i _
    simpa using (hd (d i)).clm_apply (hasDerivAt_const t (v i))

end Dar.Prekopa
