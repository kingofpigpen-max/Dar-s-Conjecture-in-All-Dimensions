module

public import Dar.DensityPatch
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

/-!
# Transfer to an injective chart

Complete the image of the reference measure off the patch by a
dominating measure. Its values on the patch are unchanged, so that
the three Radon–Nikodym derivatives can be pulled back simultaneously.
-/

open Set MeasureTheory

namespace Dar.Boundary.Chart

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y]
  {φ : X → Y} {A : Set X} {η : Measure X} {Z μ : Measure Y} {f : X → ℝ}

noncomputable def completion (η : Measure X) (φ : X → Y) (A : Set X) (Z : Measure Y) :=
  (η.restrict A).map φ + Z.restrict (φ '' A)ᶜ

def ChartRep (η : Measure X) (φ : X → Y) (A : Set X) (μ : Measure Y) (f : X → ℝ) : Prop :=
  ∀ D, MeasurableSet D → D ⊆ A → μ (φ '' D) = η.withDensity (fun x => ENNReal.ofReal (f x)) D

theorem ChartRep.ac (h : ChartRep η φ A μ f) (ha : MeasurableSet A)
    (hφ : Measurable φ) (hi : InjOn φ A) (hz : μ ≤ Z) : μ ≪ completion η φ A Z := by
  have hm := ha.image_of_measurable_injOn hφ hi
  have h₁ : μ.restrict (φ '' A) ≪ (η.restrict A).map φ := by
    apply Measure.AbsolutelyContinuous.mk
    intro s hs hzero
    rw [Measure.map_apply hφ hs,Measure.restrict_apply (hφ hs)] at hzero
    rw [Measure.restrict_apply hs,← image_preimage_inter, h _ ((hφ hs).inter ha) inter_subset_right]
    exact withDensity_absolutelyContinuous _ _ hzero
  have h₂ : μ.restrict (φ '' A)ᶜ ≪ Z.restrict (φ '' A)ᶜ :=
    Measure.absolutelyContinuous_of_le (Measure.restrict_mono Subset.rfl hz)
  simpa only [completion,Measure.restrict_add_restrict_compl hm] using h₁.add h₂

variable [IsFiniteMeasure η] [IsFiniteMeasure Z] [IsFiniteMeasure μ]

omit [StandardBorelSpace X] [MeasurableSpace.CountablySeparated Y] in
instance finite_completion (η : Measure X) [IsFiniteMeasure η] (φ : X → Y) (A : Set X)
    (Z : Measure Y) [IsFiniteMeasure Z] : IsFiniteMeasure (completion η φ A Z) := by
  unfold completion
  infer_instance

theorem ChartRep.deriv (h : ChartRep η φ A μ f) (ha : MeasurableSet A)
    (hφ : Measurable φ) (hi : InjOn φ A) (hz : μ ≤ Z)
    (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) :
    ∀ᵐ x ∂η.restrict A, (μ.rnDeriv (completion η φ A Z) (φ x)).toReal = f x := by
  let W := completion η φ A Z
  have he : (fun x => μ.rnDeriv W (φ x)) =ᵐ[η.restrict A] fun x => ENNReal.ofReal (f x) := by
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite ((Measure.measurable_rnDeriv _ _).comp hφ)
      hf.ennreal_ofReal
    intro D hD _
    let S := D ∩ A
    have hm : MeasurableSet S := hD.inter ha
    have hs := hm.image_of_measurable_injOn hφ (hi.mono inter_subset_right)
    have ht : W.restrict (φ '' S) = ((η.restrict A).map φ).restrict (φ '' S) := by
      have hd : φ '' S ∩ (φ '' A)ᶜ = ∅ :=
        Set.sdiff_eq_empty.mpr (image_mono inter_subset_right)
      simp only [W,completion,Measure.restrict_add]
      rw [Measure.restrict_restrict hs,hd,Measure.restrict_empty,add_zero]
    rw [Measure.restrict_restrict hD,← withDensity_apply (fun x => ENNReal.ofReal (f x)) hm,← h S hm inter_subset_right,
      ← Measure.setLIntegral_rnDeriv (h.ac ha hφ hi hz)]
    change _ = ∫⁻ y in φ '' S, μ.rnDeriv W y ∂W
    rw [ht,setLIntegral_map hs (Measure.measurable_rnDeriv _ _) hφ,
      Measure.restrict_restrict (hφ hs),hi.preimage_image_inter inter_subset_right]
    rfl
  filter_upwards [he] with x hx
  exact (congrArg ENNReal.toReal hx).trans (ENNReal.toReal_ofReal (hn _))

end Dar.Boundary.Chart
