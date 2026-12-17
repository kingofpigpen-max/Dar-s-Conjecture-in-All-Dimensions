module

public import Dar.NormalOrder
public import Dar.MeanJensen

@[expose] public section

/-!
# Passing a geometric-mean upper bound to densities

All three fields are disintegrated over the same normal. Positivity
and integrability persist along almost every fiber, and the
inequality holds there for every test vector simultaneously.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace Dar.Over
open GeometricMean

variable {I J V : Type*} [MeasurableSpace I] [MeasurableSpace J]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {μ : Measure I} {η : Measure J} {π : I → J}
  {A B C : I → V →L[ℝ] V} {X Y H : J → V →L[ℝ] V} {p c : ℝ}

theorem mean_integral (hp : p ∈ Ioo 0 1) (hc : 0 ≤ c)
    [SFinite μ] (ha : Integrable A μ) (hb : Integrable B μ) (hi : Integrable C μ)
    (hA : ∀ᵐ i ∂μ, (A i).IsPositive) (hB : ∀ᵐ i ∂μ, (B i).IsPositive)
    (hle : ∀ᵐ i ∂μ, ∀ x : V, ⟪C i x,x⟫ ≤ c *
      mean p (fun y => ⟪A i y,y⟫) (fun y => ⟪B i y,y⟫) x) (x : V) :
    ⟪(∫ i, C i ∂μ) x,x⟫ ≤ c * mean p (fun y => ⟪(∫ i, A i ∂μ) y,y⟫)
      (fun y => ⟪(∫ i, B i ∂μ) y,y⟫) x := by
  have hF : ∀ᵐ i ∂μ, Positive (fun y => ⟪A i y,y⟫) ∧ Continuous (fun y => ⟪A i y,y⟫) :=
    hA.mono (fun _ hh => ⟨positive_form hh.toLinearMap,by fun_prop⟩)
  have hG : ∀ᵐ i ∂μ, Positive (fun y => ⟪B i y,y⟫) ∧ Continuous (fun y => ⟪B i y,y⟫) :=
    hB.mono (fun _ hh => ⟨positive_form hh.toLinearMap,by fun_prop⟩)
  have hj := jensen hp hF hG (test_integrable ha) (test_integrable hb) x
  simp_rw [test_integral ha,test_integral hb] at hj
  rw [← test_integral hi x]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hj hc)
  rw [← integral_const_mul]
  exact integral_mono_ae (test_integrable hi x)
    ((mean_integrable hp hF hG (test_integrable ha) (test_integrable hb) x).const_mul c)
    (hle.mono fun _ h => h x)

theorem mean_density [IsFiniteMeasure μ] [IsFiniteMeasure η]
    [StandardBorelSpace I] [Nonempty I]
    (hp : p ∈ Ioo 0 1) (hc : 0 ≤ c) (hπ : Measurable π) (hac : μ.map π ≪ η)
    (ha : Over η μ π A X) (hb : Over η μ π B Y) (hi : Over η μ π C H)
    (hA : ∀ᵐ i ∂μ, (A i).IsPositive) (hB : ∀ᵐ i ∂μ, (B i).IsPositive)
    (hle : ∀ᵐ i ∂μ, ∀ x : V, ⟪C i x,x⟫ ≤ c *
      mean p (fun y => ⟪A i y,y⟫) (fun y => ⟪B i y,y⟫) x) :
    ∀ᵐ u ∂η, ∀ x : V, ⟪H u x,x⟫ ≤ c *
      mean p (fun y => ⟪X u y,y⟫) (fun y => ⟪Y u y,y⟫) x := by
  filter_upwards [ha.unique (fiber_density hπ hac ha.source),
    hb.unique (fiber_density hπ hac hb.source),hi.unique (fiber_density hπ hac hi.source),
    fiber_integrable η hπ ha.source,fiber_integrable η hπ hb.source,
    fiber_integrable η hπ hi.source,fiber_ae η hπ hA,fiber_ae η hπ hB,fiber_ae η hπ hle]
    with u hua hub hui ha' hb' hi' hA' hB' hle'
  rw [hua,hub,hui]
  exact mean_integral hp hc ha' hb' hi' hA' hB' hle'

end Dar.Over
