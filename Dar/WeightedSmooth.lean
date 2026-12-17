module

public import Dar.WeightedData

@[expose] public section

/-!
# The homotopy formula with a smooth scalar weight
-/

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff NNReal

namespace Dar.Gibbs
open Competitor

noncomputable section

namespace Weighted

variable {n k : ℕ}
open Dar.Gibbs.Path

variable {Γ Q : E n → E n} {J U : Set (E n)} {K : ℝ≥0}
  {β : Field n k} {φ ψ : E n → ℝ} {e : Fin (k+2) → E n}
  {L : Set (Data n)}


private theorem integrable_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [TopologicalSpace Y] [T2Space Y] [OpensMeasurableSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {L : Set Y} (hL : IsCompact L)
    {f : Y → ℝ} (hf : ContinuousOn f L) {p : X → Y}
    (hm : Measurable p) (hp : ∀ᵐ x ∂μ, p x ∈ L) :
    Integrable (fun x => f (p x)) μ := by
  obtain ⟨C,hC⟩ := hL.exists_bound_of_continuousOn hf
  have hme := (Over.indicator_measurable hL.measurableSet
    (continuousOn_iff_continuous_domRestrict.mp hf).stronglyMeasurable).comp_measurable hm
  exact (integrable_const C).mono'
    (hme.aestronglyMeasurable.congr (hp.mono fun x hx => indicator_of_mem hx _))
    (hp.mono fun x hx => hC _ hx)

theorem lhs_smooth (Γ Q : E n → E n) (β : Field n k) (φ ψ : E n → ℝ)
    (e : Fin (k+2) → E n) (y : E n) :
    lhs β φ e ((sample Γ Q (0,y),sample Γ Q (1,y)),fderiv ℝ ψ y) =
      ∑ i : Fin (k+2), (-1:ℝ)^i.val * ends β (test φ ψ (e i)) (e ∘ i.succAbove)
        (sample Γ Q (0,y),sample Γ Q (1,y)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ends_sample,ends_sample,test]
  ring

theorem rhs_smooth (Γ Q : E n → E n) (β : Field n k) (hφ : ContDiff ℝ ∞ φ)
    (hψ : ContDiff ℝ ∞ ψ) (e : Fin (k+2) → E n) (s : ℝ) (y : E n) :
    (∑ i : Fin (k+2), (-1:ℝ)^i.val *
      flux β (test φ ψ (e i)) (e ∘ i.succAbove) (sample Γ Q (s,y))) =
      -rhs β φ e (sample Γ Q (s,y),fderiv ℝ ψ y) :=
  skew_deriv hφ hψ y e (fun v => weakPull Γ β (linearPath Q s y)
    (Fin.cons (Q y-y) (linearPart Q s y ∘ v)))

variable (hJ : IsCompact J) (hU : IsOpen U)
    (hΓ : LipschitzWith K Γ) (hQ : LocallyLipschitz Q)
    (hpath : ∀ s ∈ interval, ∀ y ∈ J, Γ (linearPath Q s y) ∈ U)
    (h₀ : ∀ᵐ y ∂volume.restrict J, DifferentiableAt ℝ Γ y)
    (h₁ : ∀ᵐ y ∂volume.restrict J, DifferentiableAt ℝ Γ (Q y))
    (hₜ : ∀ᵐ s ∂volume.restrict interval,
      ∀ᵐ y ∂volume.restrict J, DifferentiableAt ℝ Γ (linearPath Q s y))
    (hβ : ContDiffOn ℝ ∞ β U) (hc : ∀ x ∈ U, extDeriv β x = 0)
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ J)

include hJ hU hΓ hQ hpath h₀ h₁ hₜ hβ hc hφ hs in
theorem smooth (hψ : ContDiff ℝ ∞ ψ) (e : Fin (k+2) → E n) :
    Formula Γ Q β φ ψ e J := by
  let : IsFiniteMeasure (volume.restrict J) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hJ.measure_lt_top⟩
  let : IsFiniteMeasure (volume.restrict interval) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  obtain ⟨L,hL,hlu,hv⟩ := compact_samples hJ hU hΓ hQ hpath
  have hm := sample_measurable hΓ.continuous hQ.continuous
  let : OpensMeasurableSpace (Data n) := inferInstance
  let : SecondCountableTopology (Data n) := inferInstance
  let A (i : Fin (k+2)) y := ends β (test φ ψ (e i)) (e ∘ i.succAbove)
    (sample Γ Q (0,y),sample Γ Q (1,y))
  let B (i : Fin (k+2)) (p : ℝ × E n) := flux β (test φ ψ (e i)) (e ∘ i.succAbove)
    (sample Γ Q p)
  have ha (i : Fin (k+2)) : IntegrableOn (A i) J := by
    refine integrable_comp (hL.prod hL)
      (ends_continuous hβ.continuousOn (test_smooth hφ hψ (e i)).continuous (e ∘ i.succAbove) hlu)
      ((hm.comp (measurable_const.prodMk measurable_id)).prodMk
        (hm.comp (measurable_const.prodMk measurable_id))) ?_
    filter_upwards [ae_restrict_mem hJ.measurableSet] with y hy
    exact ⟨hv ⟨left_mem_Icc.mpr zero_le_one,hy⟩,hv ⟨right_mem_Icc.mpr zero_le_one,hy⟩⟩
  have hb (i : Fin (k+2)) :
      Integrable (B i) ((volume.restrict interval).prod (volume.restrict J)) := by
    refine integrable_comp hL
      (flux_continuous hβ.continuousOn (test_smooth hφ hψ (e i)) (e ∘ i.succAbove) hlu) hm ?_
    exact ((Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hJ.measurableSet))).mono
        fun p hp => hv hp
  have h (i : Fin (k+2)) : (∫ y in J, A i y) =
      -(∫ p, B i p ∂(volume.restrict interval).prod (volume.restrict J)) := by
    rw [integral_prod _ (hb i)]
    simp only [A,B,ends_sample,flux_sample]
    exact weak_homotopy n k hJ hU hΓ hQ hpath h₀ h₁ hₜ β hβ hc _
      (test_smooth hφ hψ _) ((test_support _ _ _).trans hs) _
  let C (p : ℝ × E n) := ∑ i : Fin (k+2), (-1:ℝ)^i.val * B i p
  have hh : Integrable C ((volume.restrict interval).prod (volume.restrict J)) :=
    integrable_finsetSum _ fun i _ => (hb i).const_mul ((-1:ℝ)^i.val)
  have htotal : (∫ y in J, ∑ i : Fin (k+2), (-1:ℝ)^i.val * A i y) =
      -(∫ p, C p ∂(volume.restrict interval).prod (volume.restrict J)) := by
    unfold C
    rw [integral_finsetSum _ (fun i _ => (ha i).const_mul ((-1:ℝ)^i.val)),
      integral_finsetSum _ (fun i _ => (hb i).const_mul ((-1:ℝ)^i.val))]
    simp only [integral_const_mul,h,mul_neg,Finset.sum_neg_distrib]
  rw [integral_prod _ hh] at htotal
  simp only [A,B,C,rhs_smooth Γ Q β hφ hψ,integral_neg,neg_neg] at htotal
  simpa only [Formula,lhs_smooth] using htotal

end Weighted

end

end Dar.Gibbs
