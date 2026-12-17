module

public import Dar.DensityPatch

@[expose] public section

open Set MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal

namespace Dar.Boundary.Chart

variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  {η : Measure X} [IsFiniteMeasure η] {ν : Y → Measure X}
  {Γ : X → Set Y} {A : ℕ → Set X} {O : ℕ → Set Y}

/-!
# Agreement on all overlaps

Equality of the measures gives agreement almost everywhere for one
fixed section. Compare on a countable dense set, then use continuity
to obtain agreement for all the sections at once.
-/

namespace DensityPatch

variable {a b : Set X} {o p : Set Y} (P : DensityPatch η ν a o) (Q : DensityPatch η ν b p)

omit [SecondCountableTopology Y] [BorelSpace Y] in
theorem agree_at (ha : MeasurableSet a) (hb : MeasurableSet b)
    {y : Y} (hy : y ∈ o ∩ p) :
    ∀ᵐ x ∂η, x ∈ a ∩ b → P.g (x,y) = Q.g (x,y) := by
  have hm := ha.inter hb
  have he : (η.restrict (a ∩ b)).withDensity (fun x => ENNReal.ofReal (P.g (x,y))) =
      (η.restrict (a ∩ b)).withDensity (fun x => ENNReal.ofReal (Q.g (x,y))) := by
    rw [← restrict_withDensity hm,← restrict_withDensity hm,← P.represents y hy.1,
      ← Q.represents y hy.2,Measure.restrict_restrict hm,Measure.restrict_restrict hm,
      inter_eq_self_of_subset_left inter_subset_left,inter_eq_self_of_subset_left inter_subset_right]
  have h₁ := (P.measurable.comp (measurable_id.prodMk (measurable_const (a := y)))).ennreal_ofReal
  have h₂ := (Q.measurable.comp (measurable_id.prodMk (measurable_const (a := y)))).ennreal_ofReal
  apply (ae_restrict_iff' hm).mp
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite h₁.aemeasurable h₂.aemeasurable).mp he]
    with x hx
  exact (ENNReal.ofReal_eq_ofReal_iff (P.nonneg x y hy.1) (Q.nonneg x y hy.2)).mp hx

omit [BorelSpace Y] in
theorem agree (ha : MeasurableSet a) (hb : MeasurableSet b) (ho : IsOpen o) (hp : IsOpen p) :
    ∀ᵐ x ∂η, x ∈ a ∩ b → ∀ y ∈ o ∩ p, P.g (x,y) = Q.g (x,y) := by
  let D := o ∩ p ∩ range (denseSeq Y)
  have hc : D.Countable := (countable_range _).mono inter_subset_right
  have hd : o ∩ p ⊆ closure D :=
    fun y hy => (ho.inter hp).inter_closure ⟨hy,denseRange_denseSeq Y y⟩
  have hall : ∀ᵐ x ∂η, ∀ y ∈ D, x ∈ a ∩ b → P.g (x,y) = Q.g (x,y) :=
    (ae_ball_iff hc).mpr fun y hy => P.agree_at Q ha hb hy.1
  filter_upwards [hall] with x hx
  intro h y hy
  have hD : EqOn (fun z => P.g (x,z)) (fun z => Q.g (x,z)) D := fun z hz => hx z hz h
  exact hD.of_subset_closure ((P.smooth x).continuousOn.mono inter_subset_left)
    ((Q.smooth x).continuousOn.mono inter_subset_right) inter_subset_left hd hy

end DensityPatch

end Dar.Boundary.Chart
