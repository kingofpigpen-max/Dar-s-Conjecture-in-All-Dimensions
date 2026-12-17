module

public import Dar.DensityPaste

@[expose] public section

open Set MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal

namespace Dar.Boundary.Chart

variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  {η : Measure X} [IsFiniteMeasure η] {ν : Y → Measure X}
  {Γ : X → Set Y} {A : ℕ → Set X} {O : ℕ → Set Y}

/-!
# Reconstruction of the section measures
-/

omit [SecondCountableTopology Y] [BorelSpace Y] [IsFiniteMeasure η] in
theorem recover_density (P : ∀ i, DensityPatch η ν (A i) (O i))
    (ha : ∀ i, MeasurableSet (A i))
    (hcov : ∀ x y, y ∈ Γ x ↔ ∃ i, x ∈ A i ∧ y ∈ O i)
    {f : X × Y → ℝ} (hf : ∀ x y, y ∉ Γ x → f (x,y) = 0)
    (hag : ∀ᵐ x ∂η, ∀ i, x ∈ A i → ∀ y ∈ O i, f (x,y) = (P i).g (x,y)) (y : Y) :
    (ν y).restrict {x | y ∈ Γ x} = η.withDensity (fun x => ENNReal.ofReal (f (x,y))) := by
  let D := {x | y ∈ Γ x}
  let I := {i | y ∈ O i}
  have hu : D = ⋃ i : I, A i.val := by
    ext x
    exact (hcov x y).trans ⟨fun ⟨i,hx,hi⟩ => mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩,
      fun h => let ⟨i,hx⟩ := mem_iUnion.mp h; ⟨i.val,hx,i.property⟩⟩
  have hm : MeasurableSet D := hu.symm ▸ MeasurableSet.iUnion fun i : I => ha i.val
  let g (x : X) := ENNReal.ofReal (f (x,y))
  have hg : D.indicator g = g := by
    ext x
    by_cases h : x ∈ D
    · exact indicator_of_mem h _
    rw [indicator_of_notMem h]
    simp [g,hf x y h]
  change (ν y).restrict D = η.withDensity g
  have hd : (η.withDensity g).restrict D = η.withDensity g := by
    rw [restrict_withDensity hm,← withDensity_indicator hm,hg]
  refine Eq.trans ?_ hd
  rw [hu,Measure.restrict_iUnion_congr]
  intro i
  have ha' := ha i.val
  have he := (P i.val).represents y i.property
  calc
    _ = ((ν y).restrict (A i.val)).restrict (A i.val) := by
      rw [Measure.restrict_restrict ha',inter_self]
    _ = _ := by
      rw [he,restrict_withDensity ha',restrict_withDensity ha']
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_of_ae hag,ae_restrict_mem ha'] with x hx h
      exact congrArg ENNReal.ofReal (hx i.val h y i.property).symm

/-!
# A smooth Radon–Nikodym density on the section parameters

A countable covering by measurable rectangles suffices. On any fixed
fiber the alternatives of strict positivity and vanishing extend
from a single parameter box by connectedness.
-/

theorem chart_density (η : Measure X) [IsFiniteMeasure η] (Γ : X → Set Y)
    (ν : Y → Measure X) (A : ℕ → Set X) (O : ℕ → Set Y)
    (hc : ∀ x, Convex ℝ (Γ x)) (ha : ∀ i, MeasurableSet (A i)) (ho : ∀ i, IsOpen (O i))
    (hcov : ∀ x y, y ∈ Γ x ↔ ∃ i, x ∈ A i ∧ y ∈ O i)
    (hr : ∀ i, ∃ (m : ℕ) (c : Fin m → Y → ℝ) (μ : Fin m → Measure X),
      (∀ j, IsFiniteMeasure (μ j) ∧ μ j ≪ η ∧ ContDiffOn ℝ 2 (c j) (O i) ∧
        ∀ y ∈ O i, 0 < c j y) ∧
      ∀ y ∈ O i, (ν y).restrict (A i) = ∑ j, ENNReal.ofReal (c j y) • μ j) :
    ∃ f : X × Y → ℝ, Measurable f ∧
      (∀ y, (ν y).restrict {x | y ∈ Γ x} = η.withDensity (fun x => ENNReal.ofReal (f (x,y)))) ∧
      (∀ x y, 0 ≤ f (x,y)) ∧ (∀ x y, y ∉ Γ x → f (x,y) = 0) ∧
      ∀ᵐ x ∂η, ContDiffOn ℝ 2 (fun y => f (x,y)) (Γ x) ∧
        ((∀ y ∈ Γ x, 0 < f (x,y)) ∨ (∀ y ∈ Γ x, f (x,y) = 0)) := by
  classical
  have hp (i) : Nonempty (DensityPatch η ν (A i) (O i)) := by
    obtain ⟨_,c,μ,h,h'⟩ := hr i
    exact density_patch (ho i) c μ h h'
  let P := fun i => Classical.choice (hp i)
  obtain ⟨f,hf,hg,hz,h⟩ := paste_density P ha ho hcov
  refine ⟨f,hf,recover_density P ha hcov hz h,hg,hz,?_⟩
  filter_upwards [h] with x hx
  constructor
  · apply contDiffOn_of_locally_contDiffOn
    intro y hy
    obtain ⟨i,hi,hi'⟩ := (hcov x y).mp hy
    exact ⟨O i,ho i,hi',(((P i).smooth x).congr (hx i hi)).mono inter_subset_right⟩
  by_cases he : ∃ y ∈ Γ x, 0 < f (x,y)
  · obtain ⟨y,hy,hpos⟩ := he
    left
    intro z hz'
    suffices 0 < f (x,y) ↔ 0 < f (x,z) from this.mp hpos
    apply (hc x).isPreconnected.induction₂ (fun y z => 0 < f (x,y) ↔ 0 < f (x,z)) _ _ _ hy hz'
    · intro u hu
      obtain ⟨i,hi,hu'⟩ := (hcov x u).mp hu
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((ho i).mem_nhds hu')] with v hv
      rw [hx i hi u hu',hx i hi v hv]
      rcases (P i).sign x with ht | ht
      · exact iff_of_true (ht u hu') (ht v hv)
      · rw [ht u hu',ht v hv]
    · exact fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂
    · exact fun _ _ _ _ h' => h'.symm
  right
  exact fun y hy => le_antisymm (not_lt.mp fun h' => he ⟨y,hy,h'⟩) (hg x y)

end Dar.Boundary.Chart
