module

public import Dar.SectionMixed
public import Dar.SectionMidpoint

@[expose] public section

open Metric

namespace Dar.Sections.Contact

/-- The strong mixed derivative estimate required for matched sections. -/
theorem cauchyLaw (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type*} (u : Ultrafilter ι) : CauchyLaw X u := by
  intro D f G E h L α C t s hm ht ht' a b i j hi hj
  have : Nontrivial X := ⟨b i,0,by
    intro h
    have := b.norm_eq_one i
    rw [h,norm_zero] at this
    exact zero_ne_one this⟩
  exact ⟨s.mixed_mem (b i) (b j) (isCompact_closedBall _ _),
    s.mixed_cauchy hm b {x | b x ∈ E} (fun _ hx => hx) (v := i) (w := j) hi hj ht ht'⟩

end Dar.Sections.Contact
