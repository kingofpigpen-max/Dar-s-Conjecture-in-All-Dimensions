module

public import Dar.NormalTest

@[expose] public section

/-!
# Bounded measurable fields on a set of normals

Measurability and bounds need only hold on the set in question.
Extension by zero gives the globally integrable tests used in
the disintegration formula.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace Dar.Over

variable {I J V : Type*} [MeasurableSpace I] [MeasurableSpace J]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {μ ν : Measure I} {π : I → J}
  {A B : I → V →L[ℝ] V} {q : J → ℝ} {f : J → V} {b : ℝ}

theorem variable_integrable (hπ : Measurable π) (ha : Integrable A μ)
    (hq : StronglyMeasurable q) (hq' : ∃ a : ℝ, ∀ u, ‖q u‖ ≤ a)
    (hf : StronglyMeasurable f) (hf' : ∃ a : ℝ, ∀ u, ‖f u‖ ≤ a) :
    Integrable (fun i => q (π i) * ⟪A i (f (π i)),f (π i)⟫) μ := by
  obtain ⟨M,hM⟩ := hq'
  obtain ⟨R,hR⟩ := hf'
  refine Integrable.bdd_mul (c := M) ?_ (hq.comp_measurable hπ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun i => hM _)
  have hcont : Continuous (fun z : (V →L[ℝ] V) × V => ⟪z.1 z.2,z.2⟫) := by fun_prop
  refine (ha.norm.mul_const (R^2)).mono' (hcont.comp_aestronglyMeasurable
    (ha.aestronglyMeasurable.prodMk (hf.comp_measurable hπ).aestronglyMeasurable)) ?_
  refine Filter.Eventually.of_forall (fun i => ?_)
  have hh := hR (π i)
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul ((A i).le_opNorm_of_le hh)
    hh (norm_nonneg _) (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hh))).trans_eq
      (by ring))

theorem indicator_measurable {W : Type*} [NormedAddCommGroup W] {S : Set J}
    (hs : MeasurableSet S) {g : J → W} (hg : StronglyMeasurable (S.domRestrict g)) :
    StronglyMeasurable (S.indicator g) := by
  classical
  have he : S.indicator g = fun x => if hx : x ∈ S then S.domRestrict g ⟨x,hx⟩ else (0 : W) := by
    ext x
    by_cases h : x ∈ S <;> simp [h,Set.domRestrict]
  rw [he]
  exact StronglyMeasurable.dite (f := S.domRestrict g) (g := fun _ => 0)
    hg stronglyMeasurable_const hs

omit [MeasurableSpace J] in
theorem indicator_bound {W : Type*} [NormedAddCommGroup W] {S : Set J}
    {g : J → W} (hg : ∃ a : ℝ, ∀ u ∈ S, ‖g u‖ ≤ a) :
    ∃ a : ℝ, ∀ u, ‖S.indicator g u‖ ≤ a := by
  obtain ⟨a,ha⟩ := hg
  refine ⟨max a 0,fun u => ?_⟩
  by_cases hu : u ∈ S
  · rw [indicator_of_mem hu]
    exact (ha u hu).trans (le_max_left _ _)
  rw [indicator_of_notMem hu,norm_zero]
  exact le_max_right _ _

theorem bounded_test [FiniteDimensional ℝ V] [StandardBorelSpace I] [Nonempty I]
    [MeasurableEq J] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hπ : Measurable π) (ha : Integrable A μ) (hb : Integrable B ν)
    (hd : ∀ S : Set J, MeasurableSet S → ∀ x : V,
      b * (∫ i in π ⁻¹' S, ⟪B i x,x⟫ ∂ν) ≤ ∫ i in π ⁻¹' S, ⟪A i x,x⟫ ∂μ)
    {S : Set J} (hS : MeasurableSet S)
    (hq : StronglyMeasurable (S.domRestrict q)) (hq' : ∃ a : ℝ, ∀ u ∈ S, ‖q u‖ ≤ a)
    (hq₀ : ∀ u ∈ S, 0 ≤ q u) (hf : StronglyMeasurable (S.domRestrict f))
    (hf' : ∃ a : ℝ, ∀ u ∈ S, ‖f u‖ ≤ a) :
    b * (∫ i in π ⁻¹' S, q (π i) * ⟪B i (f (π i)),f (π i)⟫ ∂ν) ≤
      ∫ i in π ⁻¹' S, q (π i) * ⟪A i (f (π i)),f (π i)⟫ ∂μ := by
  have h₁ := indicator_measurable hS hq
  have h₂ := indicator_measurable hS hf
  have h := weighted_bound hπ ha hb hd
    (variable_integrable hπ ha h₁ (indicator_bound hq') h₂ (indicator_bound hf'))
    (variable_integrable hπ hb h₁ (indicator_bound hq') h₂ (indicator_bound hf'))
    hS (fun u hu => by rw [indicator_of_mem hu]; exact hq₀ u hu)
  have he (C : I → V →L[ℝ] V) (τ : Measure I) :
      (∫ i in π ⁻¹' S, S.indicator q (π i) *
        ⟪C i (S.indicator f (π i)),S.indicator f (π i)⟫ ∂τ) =
      ∫ i in π ⁻¹' S, q (π i) * ⟪C i (f (π i)),f (π i)⟫ ∂τ := by
    apply setIntegral_congr_fun (hπ hS)
    intro i hi
    have hm : π i ∈ S := hi
    dsimp
    rw [indicator_of_mem hm,indicator_of_mem hm]
  rwa [he,he] at h

end Dar.Over
