module

public import Dar.NormalBounded
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# Testing bounded data on a compact set

A measurable family takes values in a fixed compact set for all
sufficiently large indices. A continuous test on the compact set
passes through both integrations. The outer measure may be an atom
at a prescribed endpoint of the homotopy.
-/

open Set MeasureTheory Filter Topology

namespace Dar.Gibbs.Path

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [TopologicalSpace Z] [T2Space Z] [OpensMeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {I : Set X} {J : Set Y} {L : Set Z} {f : Z → ℝ}

theorem samples (hI : ∀ᵐ x ∂μ, x ∈ I) (hJ : ∀ᵐ y ∂ν, y ∈ J)
    (hL : IsCompact L) (hf : ContinuousOn f L)
    {p : X × Y → Z} {q : ℕ → X × Y → Z}
    (hm : ∀ i, Measurable (q i))
    (hv : ∀ᶠ i in atTop, MapsTo (q i) (I ×ˢ J) L)
    (ht : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, Tendsto (fun i => q i (x,y)) atTop (𝓝 (p (x,y)))) :
    Tendsto (fun i => ∫ x, ∫ y, f (q i (x,y)) ∂ν ∂μ)
      atTop (𝓝 (∫ x, ∫ y, f (p (x,y)) ∂ν ∂μ)) := by
  obtain ⟨M,hM⟩ := hL.exists_bound_of_continuousOn hf
  have hme : StronglyMeasurable (L.indicator f) :=
    Over.indicator_measurable hL.measurableSet (continuousOn_iff_continuous_domRestrict.mp hf).stronglyMeasurable
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M * ν.real univ)
  · filter_upwards [hv] with i hi
    have h : StronglyMeasurable (fun z => L.indicator f (q i z)) :=
      hme.comp_measurable (hm i)
    have h' : StronglyMeasurable (fun x => ∫ y, L.indicator f (q i (x,y)) ∂ν) :=
      h.integral_prod_right'
    refine h'.aestronglyMeasurable.congr ?_
    filter_upwards [hI] with x hx
    apply integral_congr_ae
    filter_upwards [hJ] with y hy
    exact indicator_of_mem (hi (show (x,y) ∈ I ×ˢ J from ⟨hx,hy⟩)) _
  · filter_upwards [hv] with i hi
    filter_upwards [hI] with x hx
    apply norm_integral_le_of_norm_le_const
    filter_upwards [hJ] with y hy
    exact hM _ (hi ⟨hx,hy⟩)
  · exact integrable_const _
  · filter_upwards [hI,ht] with x hx htx
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    · filter_upwards [hv] with i hi
      have hh := hme.comp_measurable ((hm i).comp (measurable_const (a:=x) |>.prodMk measurable_id))
      refine hh.aestronglyMeasurable.congr ?_
      filter_upwards [hJ] with y hy
      exact indicator_of_mem (hi (show (x,y) ∈ I ×ˢ J from ⟨hx,hy⟩)) _
    · filter_upwards [hv] with i hi
      filter_upwards [hJ] with y hy
      exact hM _ (hi ⟨hx,hy⟩)
    · exact integrable_const _
    · filter_upwards [hJ,htx] with y hy hty
      have hh : ∀ᶠ i in atTop, q i (x,y) ∈ L := hv.mono fun _ hi => hi ⟨hx,hy⟩
      have hx' := hL.isClosed.mem_of_tendsto hty hh
      exact (hf _ hx').tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hty,hh⟩)

end Dar.Gibbs.Path
