module

public import Dar.SectionRecover
public import Dar.CurvatureLower

@[expose] public section

/-!
# Curvature forms as section integrals

We recover the operator-valued density itself. Thus the exceptional
set does not depend on the ambient exterior vector subsequently
inserted in the quadratic form.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped Pointwise RealInnerProductSpace NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor

private theorem integral_over {X Y Z V : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {η : Measure X} [IsFiniteMeasure η] {σ : Measure Y} [SFinite σ]
    {μ : Measure (X × Z)} {A : Set X} (ha : MeasurableSet A)
    {p : X × Y → X × Z} (hp : Measurable p) (h₁ : ∀ x, (p x).1 = x.1)
    {f : X × Y → ℝ≥0∞} (hf : Measurable f) (ht : ∀ x, f x < ∞)
    (he : μ.restrict (Prod.fst ⁻¹' A) = (((η.restrict A).prod σ).withDensity f).map p)
    {g : X × Z → V} {d : X → V} (hg : Measurable g)
    (hd : Over η μ Prod.fst g d) :
    ∀ᵐ x ∂η, x ∈ A →
      Integrable (fun y => (f (x,y)).toReal • g (p (x,y))) σ ∧
      d x = ∫ y, (f (x,y)).toReal • g (p (x,y)) ∂σ := by
  let H := fun z => (f z).toReal • g (p z)
  have h : Integrable H ((η.restrict A).prod σ) := by
    have hi : Integrable g (μ.restrict (Prod.fst ⁻¹' A)) := hd.source.integrableOn
    rw [he,integrable_map_measure hg.aestronglyMeasurable hp.aemeasurable,
      integrable_withDensity_iff_integrable_smul' hf (ae_of_all _ ht)] at hi
    exact hi
  have heq : d =ᵐ[η.restrict A] (fun x => ∫ y, H (x,y) ∂σ) := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun _ _ _ => hd.target.integrableOn.integrableOn)
      (fun _ _ _ => h.integral_prod_left.integrableOn) ?_
    intro B hB _
    have hp' : p ⁻¹' (Prod.fst ⁻¹' B) = B ×ˢ (univ : Set Y) := by
      ext z
      simp only [mem_preimage,h₁,mem_prod,mem_univ,and_true]
    rw [Measure.restrict_restrict hB,hd.sets _ (hB.inter ha),preimage_inter,
      ← Measure.restrict_restrict (hB.preimage measurable_fst),he,
      setIntegral_map (hB.preimage measurable_fst) hg.aestronglyMeasurable hp.aemeasurable,
      hp',setIntegral_withDensity_eq_setIntegral_toReal_smul hf
        (ae_of_all _ ht) _ (hB.prod MeasurableSet.univ)]
    simpa only [setIntegral_univ,Measure.restrict_restrict hB] using setIntegral_prod H (h.integrableOn
      (s := B ×ˢ (univ : Set Y)))
  rw [← ae_restrict_iff' ha]
  filter_upwards [h.prod_right_ae,heq] with x hx hd'
  exact ⟨hx,hd'⟩

variable {n j k : ℕ} [NeZero n] [NeZero j]
  {F : Frame n j} {K L M Y : ConvexBody (E n)}
  {s δ a : ℝ} {A : Set (U n)} {η : Measure (U n)} [IsFiniteMeasure η]
  {f : U n × (ℝ × F.Vᗮ) → ℝ} {X : U n → CurvatureOp n k}

theorem Site.forms (h : Site F K L A δ) (hn : 2 ≤ n) (hj : 2 ≤ j)
    (ha : a ∈ Ioo (0:ℝ) 1) (hi : (interior (M : Set (E n))).Nonempty)
    (hs : 0 < s) (hk : M = Y+s • unitBall n) (he : M = blend K L a)
    (hfull : ∀ u ∈ A, (interior (F.foot M u)).Nonempty)
    (hf : Site.Law F K L A η 0 f) (hx : CurvatureDensity η M Y k X) :
    ∀ᵐ u ∂η, u ∈ A →
      Integrable (fun q => F.scalar f u (a,q) • curvature Y k (F.locate M (u,q))) ∧
      X u = ∫ q, F.scalar f u (a,q) • curvature Y k (F.locate M (u,q)) := by
  have hm := h.recover_joint hn hj ha hi hs hk he hfull hf
  have hg : Measurable (fun z : U n × E n => curvature Y k z.2) :=
    (measurable_curvature Y k).comp measurable_snd
  have hh := integral_over h.meas (F.measurable_unmark M) (fun _ => rfl)
    (Frame.measurable_coeff hf.meas a) (fun _ => ENNReal.ofReal_lt_top) hm hg hx
  have heq (u : U n) (q : F.Vᗮ) : (F.coeff f a (u,q)).toReal = F.scalar f u (a,q) :=
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (hf.nonneg _ _))
  simp_rw [heq] at hh
  exact hh

end Dar.Boundary.Chart
