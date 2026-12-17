module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

/-!
# Simultaneous limits on sets of asymptotically full measure

A property holds eventually if the measures of its exceptional
sections tend to zero. This convention allows finitely many limits
in measure to be used at once, including after a change of variables
with bounded volume distortion. It requires no measurability of the
exceptional sets.
-/

open Filter Topology Set MeasureTheory
open scoped ENNReal

namespace Dar.Sections

variable {X Y F ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] {L : Filter ι}
  {μ : Measure X} {ν : Measure Y}

def full (L : Filter ι) (μ : Measure X) : Filter (ι × X) where
  sets := {S | Tendsto (fun i => μ {x | (i,x) ∉ S}) L (𝓝 0)}
  univ_sets := by simp [tendsto_const_nhds]
  sets_of_superset := by
    intro S T hs ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun _ => zero_le) fun _ => measure_mono (fun _ h => mt (@ht _) h)
  inter_sets := by
    intro S T hs ht
    have hd : Tendsto (fun i => μ {x | (i,x) ∉ S} + μ {x | (i,x) ∉ T}) L (𝓝 0) := by
      have hs' : Tendsto (fun i => μ {x | (i,x) ∉ S}) L (𝓝 0) := hs
      simpa using hs'.add (show Tendsto (fun i => μ {x | (i,x) ∉ T}) L (𝓝 0) from ht)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun _ => zero_le) fun i => ?_
    exact (measure_mono (show {x | (i,x) ∉ S ∩ T} ⊆
      {x | (i,x) ∉ S} ∪ {x | (i,x) ∉ T} from fun _ h => not_and_or.mp h)).trans
        (measure_union_le _ _)

theorem full_iff {p : ι × X → Prop} :
    (∀ᶠ z in full L μ, p z) ↔ Tendsto (fun i => μ {x | ¬ p (i,x)}) L (𝓝 0) := Iff.rfl

theorem full_fst (L : Filter ι) (μ : Measure X) : Tendsto Prod.fst (full L μ) L := by
  intro S hS
  apply tendsto_const_nhds.congr'
  filter_upwards [hS] with i hi
  simp [hi]

theorem full_tendsto [PseudoMetricSpace F] {g : ι → X → F} {v : F}
    (h : TendstoInMeasure μ g L (fun _ => v)) :
    Tendsto (fun z => g z.1 z.2) (full L μ) (𝓝 v) := by
  rw [EMetric.tendsto_nhds]
  intro ε hε
  rw [full_iff]
  simp only [not_lt]
  exact h ε hε

theorem full_transfer (r : ι → X → Y) {C : ℝ≥0∞} (hc : C ≠ ⊤)
    {D : ι → Set X} (hd : ∀ᶠ z in full L μ, z.2 ∈ D z.1)
    (hr : ∀ i S, μ (D i ∩ r i ⁻¹' S) ≤ C * ν S) :
    Tendsto (fun z => (z.1,r z.1 z.2)) (full L μ) (full L ν) := by
  intro S hS
  have ht : Tendsto (fun i => ν {y | (i,y) ∉ S}) L (𝓝 0) := hS
  have hl : Tendsto (fun i => C * ν {y | (i,y) ∉ S}) L (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ht (Or.inr hc)
  have hm : ∀ᶠ z in full L μ, z.2 ∈ D z.1 → (z.1,r z.1 z.2) ∈ S := by
    apply full_iff.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => zero_le) fun i => ?_
    apply le_trans _ (hr i {y | (i,y) ∉ S})
    exact measure_mono fun x hx => not_imp.mp hx
  exact hd.mp hm

variable [TopologicalSpace X] {x : X}

def nearPoint (L : Filter ι) (μ : Measure X) (x : X) :=
  full L μ ⊓ comap Prod.snd (𝓝 x)

theorem nearPoint_neBot [L.NeBot] (hx : ∀ S ∈ 𝓝 x, 0 < μ S) :
    (nearPoint L μ x).NeBot := by
  rw [nearPoint,inf_neBot_iff]
  intro S hS T hT
  obtain ⟨D,hD,hd⟩ := mem_comap.mp hT
  have ht : Tendsto (fun i => μ {y | (i,y) ∉ S}) L (𝓝 0) := hS
  obtain ⟨i,hi⟩ := (ht.eventually (gt_mem_nhds (hx D hD))).exists
  by_contra h
  exact hi.not_ge (measure_mono fun y hy hz => h ⟨(i,y),hz,hd hy⟩)

theorem nearPoint_snd : Tendsto Prod.snd (nearPoint L μ x) (𝓝 x) :=
  tendsto_comap.mono_left inf_le_right

end Dar.Sections
