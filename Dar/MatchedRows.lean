module

public import Dar.MatchedMidpoint
public import Dar.FullMeasureLimit

@[expose] public section

open Set Filter Topology Module MeasureTheory
open scoped ENNReal

namespace Dar.Sections
open Transverse

variable {V W ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  [MeasurableSpace V] {L : Filter ι} {μ ν : Measure V}

/-!
# Limits at matched points

The hypotheses on the three fields refer to convergence in the
coordinates of the corresponding section. A volume estimate transports
each convergence to the middle section. The row limits identify the
common quotient, while the gradient limits give the midpoint identity.
-/

structure RowLimit (L : Filter ι) (ν : Measure V) (e : W →L[ℝ] V) (U : V →L[ℝ] W)
    (g : ι → V → W) (H : ι → V → V →L[ℝ] W) : Prop where
  unit : IsUnit (U.comp e)
  gradient : Tendsto (fun z => g z.1 z.2 - U z.2) (full L ν) (𝓝 0)
  row : Tendsto (fun z => H z.1 z.2) (full L ν) (𝓝 U)

variable {e : W →L[ℝ] V} {U P Q : V →L[ℝ] W}
  {g a b : ι → V → W} {H A B : ι → V → V →L[ℝ] W}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem RowLimit.pull (h : RowLimit L ν e U g H) {r : ι → V → V}
    (ht : Tendsto (fun z => (z.1,r z.1 z.2)) (full L μ) (full L ν)) :
    Tendsto (fun z => g z.1 (r z.1 z.2) - U (r z.1 z.2)) (full L μ) (𝓝 0) ∧
    Tendsto (fun z => H z.1 (r z.1 z.2)) (full L μ) (𝓝 U) :=
  ⟨h.gradient.comp ht,h.row.comp ht⟩

theorem midpoint_of_rows [L.NeBot]
    (hm : ∀ᶠ x in 𝓝 (0:V), ∀ D ∈ 𝓝 x, 0 < μ D)
    (h₀ : RowLimit L ν e U g H) (h₁ : RowLimit L ν e P a A) (h₂ : RowLimit L ν e Q b B)
    {r s : ι → V → V}
    (ht : Tendsto (fun z => (z.1,r z.1 z.2)) (full L μ) (full L ν))
    (ht' : Tendsto (fun z => (z.1,s z.1 z.2)) (full L μ) (full L ν))
    (hle : full L μ ≤ full L ν)
    (hmatch : ∀ᶠ z in full L μ, z.2 = midpoint ℝ (r z.1 z.2) (s z.1 z.2) ∧
      g z.1 z.2 = a z.1 (r z.1 z.2) ∧ g z.1 z.2 = b z.1 (s z.1 z.2) ∧
      ∃ N : Submodule ℝ V, finrank ℝ V ≤ finrank ℝ W + finrank ℝ N ∧
        (∀ v ∈ N, H z.1 z.2 v = 0) ∧
        (∀ v ∈ N, A z.1 (r z.1 z.2) v = 0) ∧
        (∀ v ∈ N, B z.1 (s z.1 z.2) v = 0)) :
    (U.comp e).inverse = midpoint ℝ (P.comp e).inverse (Q.comp e).inverse := by
  have hh := nearPoint_neBot (L := L) hm.self_of_nhds
  have : (full L μ).NeBot := hh.mono inf_le_left
  obtain ⟨ha,hA⟩ := h₁.pull ht
  obtain ⟨hb,hB⟩ := h₂.pull ht'
  have he := h₀.row.mono_left hle
  have hr : normalizedRow e U = normalizedRow e P := by
    apply row_limit h₀.unit h₁.unit he hA
    filter_upwards [hmatch] with z hz
    obtain ⟨N,hd,hN,hA',_⟩ := hz.2.2.2
    exact ⟨N,hd,hN,hA'⟩
  have hs : normalizedRow e U = normalizedRow e Q := by
    apply row_limit h₀.unit h₂.unit he hB
    filter_upwards [hmatch] with z hz
    obtain ⟨N,hd,hN,_,hB'⟩ := hz.2.2.2
    exact ⟨N,hd,hN,hB'⟩
  apply matched_midpoint (ι × V) h₀.unit hr hs
  filter_upwards [hm] with x hx
  refine ⟨nearPoint L μ x,nearPoint_neBot hx,Prod.snd,fun z => r z.1 z.2,fun z => s z.1 z.2,
    fun z => g z.1 z.2,nearPoint_snd,?_,h₀.gradient.mono_left (inf_le_left.trans hle),?_,?_⟩
  · exact (hmatch.mono fun _ h => h.1).filter_mono inf_le_left
  · apply Tendsto.mono_left _ inf_le_left
    exact ha.congr' (hmatch.mono fun _ h => congrArg (· - _) h.2.1.symm)
  · apply Tendsto.mono_left _ inf_le_left
    exact hb.congr' (hmatch.mono fun _ h => congrArg (· - _) h.2.2.1.symm)

end Dar.Sections
