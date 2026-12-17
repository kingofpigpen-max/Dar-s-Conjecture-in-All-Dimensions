module

public import Dar.DensityOverlap

@[expose] public section

open Set MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal

namespace Dar.Boundary.Chart

variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  {η : Measure X} [IsFiniteMeasure η] {ν : Y → Measure X}
  {Γ : X → Set Y} {A : ℕ → Set X} {O : ℕ → Set Y}

/-!
# A jointly measurable version

Take the supremum of the patch densities on the rectangles. Outside
one null set they coincide on each overlap, so the supremum on any
rectangle simply gives the prescribed local version.
-/

theorem paste_density (P : ∀ i, DensityPatch η ν (A i) (O i))
    (ha : ∀ i, MeasurableSet (A i)) (ho : ∀ i, IsOpen (O i))
    (hcov : ∀ x y, y ∈ Γ x ↔ ∃ i, x ∈ A i ∧ y ∈ O i) :
    ∃ f : X × Y → ℝ, Measurable f ∧ (∀ x y, 0 ≤ f (x,y)) ∧
      (∀ x y, y ∉ Γ x → f (x,y) = 0) ∧
      ∀ᵐ x ∂η, ∀ i, x ∈ A i → ∀ y ∈ O i, f (x,y) = (P i).g (x,y) := by
  let u (i : ℕ) := (A i ×ˢ O i).indicator fun z => ENNReal.ofReal ((P i).g z)
  let f := fun z => (⨆ i, u i z).toReal
  have hu (i) : Measurable (u i) :=
    (P i).measurable.ennreal_ofReal.indicator ((ha i).prod (ho i).measurableSet)
  refine ⟨f,(Measurable.iSup hu).ennreal_toReal,fun _ _ => ENNReal.toReal_nonneg,?_,?_⟩
  · intro x y hy
    have he (i : ℕ) : u i (x,y) = 0 :=
      indicator_of_notMem (fun h => hy ((hcov x y).mpr ⟨i,h⟩)) _
    simp [f,he]
  have hag : ∀ᵐ x ∂η, ∀ i j, x ∈ A i ∩ A j →
      ∀ y ∈ O i ∩ O j, (P i).g (x,y) = (P j).g (x,y) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      (P i).agree (P j) (ha i) (ha j) (ho i) (ho j)
  filter_upwards [hag] with x hx
  intro i hi y hy
  have he : (⨆ j, u j (x,y)) = ENNReal.ofReal ((P i).g (x,y)) := by
    refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le i ?_)
    · by_cases hj : (x,y) ∈ A j ×ˢ O j
      · simp only [u,le_refl,indicator_of_mem hj,hx j i ⟨hj.1,hi⟩ y ⟨hj.2,hy⟩]
      · simp only [u,indicator_of_notMem hj]
        exact zero_le
    · simp only [u,le_refl,indicator_of_mem (show (x,y) ∈ A i ×ˢ O i from ⟨hi,hy⟩)]
  exact (congrArg ENNReal.toReal he).trans (ENNReal.toReal_ofReal ((P i).nonneg x y hy))

end Dar.Boundary.Chart
