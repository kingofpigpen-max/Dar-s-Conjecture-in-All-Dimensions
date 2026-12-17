module

public import Dar.NormalCoupling
public import Dar.NormalJensen

@[expose] public section

/-!
# The common normal marginal of the two sum kernels

The contact kernel uses part of the second target. Disintegrating
the two sum kernels against their common source leaves the difference
between the second target and the contact term in the geometric mean.
-/

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace Dar.Over
open GeometricMean

variable {I J V : Type*} [MeasurableSpace I] [MeasurableSpace J]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {τ₁ τ₂ Λ₂ Λ₃ : Measure I} {η : Measure J} {π : I → J} {κ κ₁ κ₂ : Kernel I I}
  {A B C : I → V →L[ℝ] V} {X Y H U : J → V →L[ℝ] V} {p c : ℝ}

theorem conditional_bound [IsFiniteMeasure Λ₃] [IsFiniteMeasure η]
    [StandardBorelSpace I] [Nonempty I]
    (hp : p ∈ Ioo 0 1) (hc : 0 ≤ c) (hπ : Measurable π) (hac : Λ₃.map π ≪ η)
    (hx : Over η τ₁ π A X) (hy : Over η τ₂ π B Y)
    (hu : Over η Λ₂ π B U) (hh : Over η Λ₃ π C H)
    (ha : ∀ᵐ i ∂τ₁, (A i).IsPositive) (hb : ∀ᵐ i ∂τ₂, (B i).IsPositive)
    (h₁ : κ₁ ∘ₘ Λ₃ ≤ τ₁) (h₂ : κ ∘ₘ Λ₂ + κ₂ ∘ₘ Λ₃ ≤ τ₂)
    (he : ∀ᵐ i ∂Λ₂, ∀ᵐ j ∂κ i, π j = π i)
    (he₁ : ∀ᵐ i ∂Λ₃, ∀ᵐ j ∂κ₁ i, π j = π i)
    (he₂ : ∀ᵐ i ∂Λ₃, ∀ᵐ j ∂κ₂ i, π j = π i)
    (hcontact : ∀ᵐ i ∂Λ₂, ∀ x : V, ⟪B i x,x⟫ ≤ ∫ j, ⟪B j x,x⟫ ∂κ i)
    (hsum : ∀ᵐ i ∂Λ₃, ∀ x : V, ⟪C i x,x⟫ ≤ c *
      mean p (fun y => ∫ j, ⟪A j y,y⟫ ∂κ₁ i) (fun y => ∫ j, ⟪B j y,y⟫ ∂κ₂ i) x) :
    ∀ᵐ u ∂η, (∀ x : V, ⟪U u x,x⟫ ≤ ⟪Y u x,x⟫) ∧
      ∀ x : V, ⟪H u x,x⟫ ≤ c * mean p (fun y => ⟪X u y,y⟫)
        (fun y => ⟪Y u y,y⟫ - ⟪U u y,y⟫) x := by
  have h₂' := (Measure.le_add_left le_rfl).trans h₂
  have hi := hx.source.mono_measure h₁
  have hj := hy.source.mono_measure h₂'
  have hA := average_positive hi (ae_mono h₁ ha)
  have hB := average_positive hj (ae_mono h₂' hb)
  obtain ⟨R,hR⟩ := exists_density hπ hac (average_integrable hi)
  obtain ⟨S,hS⟩ := exists_density hπ hac (average_integrable hj)
  have hsum' := mean_density hp hc hπ hac hR hS hh hA hB (by
    filter_upwards [hsum,average_test hi,average_test hj] with i h ha' hb'
    simp_rw [ha',hb']
    exact h)
  have hR' := dominated hx (hR.average_density hi hπ he₁) h₁ ha
  have hS' := contact_order hπ hy hu (hS.average_density hj hπ he₂) h₂ hb he hcontact
  filter_upwards [hR.positive hπ hac hA,hS.positive hπ hac hB,hR',hS',hsum']
    with u hr hs hr' hs' hz
  have hy' (x : V) := le_sub_iff_add_le'.mpr (hs' x)
  have hy'' (x : V) := (hs.inner_nonneg_left x).trans (hy' x)
  refine ⟨fun x => sub_nonneg.mp (hy'' x),fun x => (hz x).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hc
  exact GeometricMean.mono hp (positive_form hr.toLinearMap) (positive_form hs.toLinearMap)
    ⟨fun x => (hr.inner_nonneg_left x).trans (hr' x),by simp⟩ ⟨hy'',by simp⟩ hr' hy' x

end Dar.Over
