module

public import Dar.FacetDensity

@[expose] public section

/-!
# Finite expansion of the area measure on a section simplex

Expand the mixed area measure one slot at a time. The coefficient
of every resulting measure is a monomial in the positive weights.
The fixed summand contributes the constant factor one.
-/

open Set ConvexBody Convex MeasureTheory
open scoped Pointwise ENNReal

namespace Dar.Boundary.Chart
open Competitor

variable {ι : Type} [Fintype ι] {j : ℕ}

private def Expansion (f : (ι → ℝ) → Measure (U j)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (d : J → (ι → ℝ) → ℝ) (μ : J → Measure (U j)),
    (∀ i, IsFiniteMeasure (μ i) ∧ ContDiff ℝ 2 (d i) ∧ ∀ w, (∀ l, 0 < w l) → 0 < d i w) ∧
    ∀ w : ι → ℝ, (∀ l, 0 < w l) → f w = ∑ i, ENNReal.ofReal (d i w) • μ i

namespace Expansion
variable {f g : (ι → ℝ) → Measure (U j)}

private theorem const (μ : Measure (U j)) [IsFiniteMeasure μ] : Expansion (ι := ι) (fun _ => μ) :=
  ⟨Unit,inferInstance,fun _ _ => 1,fun _ => μ,
    fun _ => ⟨inferInstance,contDiff_const,fun _ _ => one_pos⟩,fun _ _ => by simp⟩

private theorem add (hf : Expansion f) (hg : Expansion g) : Expansion (fun w => f w + g w) := by
  obtain ⟨I,hI,d,μ,hi,he⟩ := hf
  obtain ⟨J,hJ,e,ν,hj,hf⟩ := hg
  refine ⟨I ⊕ J,inferInstance,Sum.elim d e,Sum.elim μ ν,?_,?_⟩
  · rintro (i|j)
    · exact hi i
    · exact hj j
  · intro w hw
    dsimp only
    rw [he _ hw,hf _ hw,Fintype.sum_sum_type]
    rfl

private theorem scale (hf : Expansion f) (l : ι) :
    Expansion (fun w => ENNReal.ofReal (w l) • f w) := by
  obtain ⟨I,hI,d,μ,hi,he⟩ := hf
  refine ⟨I,hI,fun i w => w l*d i w,μ,fun i =>
    ⟨(hi i).1,?_,fun w hw => mul_pos (hw l) ((hi i).2.2 _ hw)⟩,?_⟩
  · exact (contDiff_pi.mp (contDiff_id (n := 2) (𝕜 := ℝ) (E := ι → ℝ)) l).mul (hi i).2.1
  · intro w hw
    dsimp only
    rw [he _ hw,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul,ENNReal.ofReal_mul (hw l).le]

private theorem congr (hf : Expansion f)
    (he : ∀ w : ι → ℝ, (∀ l, 0 < w l) → f w = g w) : Expansion g := by
  obtain ⟨I,hI,d,μ,hi,h⟩ := hf
  exact ⟨I,hI,d,μ,hi,fun w hw => (he w hw).symm.trans (h w hw)⟩

end Expansion

private theorem slot (T : (ι → ℝ) → Fin j → ConvexBody (E (j+1))) (i : Fin j)
    (h : ∀ Y : ConvexBody (E (j+1)),
      Expansion (fun w => mixedSurfaceAreaMeasure (Function.update (T w) i Y)))
    (C : ι → ConvexBody (E (j+1))) (Z : ConvexBody (E (j+1))) (s : Finset ι) :
    Expansion (fun w => mixedSurfaceAreaMeasure (Function.update (T w) i
      ((∑ l ∈ s, w l • C l)+Z))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h Z
  | @insert l s hl ih =>
    apply (((h (C l)).scale l).add ih).congr
    intro w hw
    rw [Finset.sum_insert hl,add_assoc,mixedSurfaceAreaMeasure_update_add _ _ (w l • C l) _]
    have he := mixedSurfaceAreaMeasure_update_smul (Function.update (T w) i (C l)) i (hw l).le
    rw [Function.update_self,Function.update_idem] at he
    rw [he]

private theorem slots (C : ι → ConvexBody (E (j+1))) (Z : ConvexBody (E (j+1)))
    (s : Finset (Fin j)) (T : Fin j → ConvexBody (E (j+1))) :
    Expansion (fun w => mixedSurfaceAreaMeasure
      (fun i => if i ∈ s then (∑ l, w l • C l)+Z else T i)) := by
  classical
  induction s using Finset.induction_on generalizing T with
  | empty => simpa using Expansion.const (ι := ι) (mixedSurfaceAreaMeasure T)
  | @insert i s hi ih =>
    let U := fun (w : ι → ℝ) (a : Fin j) => if a ∈ s then (∑ l, w l • C l)+Z else T a
    have hu (Y : ConvexBody (E (j+1))) :
        Expansion (fun w => mixedSurfaceAreaMeasure (Function.update (U w) i Y)) := by
      apply (ih (Function.update T i Y)).congr
      intro w _
      congr 1
      funext a
      by_cases ha : a = i <;> simp [ha,U,hi]
    apply (slot U i hu C Z Finset.univ).congr
    intro w _
    congr 1
    funext a
    by_cases ha : a = i <;> simp [ha,U]

theorem mixed_expansion {j : ℕ} [NeZero j] (hj : 2 ≤ j)
    (ι : Type) [Fintype ι] [Nonempty ι] (C : ι → ConvexBody (E j)) (Z : ConvexBody (E j)) :
    ∃ (m : ℕ) (d : Fin m → (ι → ℝ) → ℝ) (μ : Fin m → Measure (U j)),
      (∀ i, IsFiniteMeasure (μ i) ∧ ContDiff ℝ 2 (d i) ∧ ∀ w, (∀ l, 0 < w l) → 0 < d i w) ∧
      ∀ w : ι → ℝ, (∀ l, 0 < w l) →
        areaMeasure (j-1) ((∑ l, w l • C l) + Z) = ∑ i, ENNReal.ofReal (d i w) • μ i := by
  obtain ⟨m,rfl⟩ : ∃ m, j = m+1 := ⟨j-1,by omega⟩
  obtain ⟨I,hI,d,μ,hi,he⟩ := slots C Z Finset.univ (fun _ => Z)
  let e := (Fintype.equivFin I).symm
  refine ⟨_,d ∘ e,μ ∘ e,fun i => hi (e i),?_⟩
  intro w hw
  rw [Nat.add_sub_cancel,areaMeasure_eq_mixedSurfaceAreaMeasure]
  have h := he w hw
  simp only [Finset.mem_univ,ite_true] at h
  rw [h]
  exact (Equiv.sum_comp e (fun i => ENNReal.ofReal (d i w) • μ i)).symm

end Dar.Boundary.Chart
