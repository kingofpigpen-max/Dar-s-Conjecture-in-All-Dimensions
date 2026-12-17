module

public import Dar.WeightedSmooth
public import Dar.WeightedScalar

@[expose] public section

/-!
# Passage from smooth to Lipschitz scalar weights

Only the first derivative of the scalar enters the two integrals.
The approximating derivatives stay in a fixed compact ball.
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
theorem formula {M : ℝ≥0} (hψ : LipschitzWith M ψ) (e : Fin (k+2) → E n) :
    Formula Γ Q β φ ψ e J := by
  let : IsFiniteMeasure (volume.restrict J) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hJ.measure_lt_top⟩
  let : IsFiniteMeasure (volume.restrict interval) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  obtain ⟨L,hL,hlu,hv⟩ := compact_samples hJ hU hΓ hQ hpath
  obtain ⟨q,N,hq,hl,ht⟩ := smooth_scalar hψ
  have hm := sample_measurable hΓ.continuous hQ.continuous
  let : OpensMeasurableSpace (Data n) := inferInstance
  let : SecondCountableTopology (Data n) := inferInstance
  let : OpensMeasurableSpace (Data n × Data n) := inferInstance
  let : SecondCountableTopology (Data n × Data n) := inferInstance
  let B := closedBall (0 : Covector n) (N:ℝ)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hmem (i) (y) : fderiv ℝ (q i) y ∈ B :=
    mem_closedBall_zero_iff.mpr (norm_fderiv_le_of_lipschitz ℝ (hl i))
  have hcon : ∀ᵐ y ∂volume.restrict J,
      Tendsto (fun i => fderiv ℝ (q i) y) atTop (𝓝 (fderiv ℝ ψ y)) := ae_restrict_of_ae ht
  have hJ' := ae_restrict_mem (μ := volume) hJ.measurableSet
  let a (r : E n → ℝ) (p : ℝ × E n) :=
    ((sample Γ Q (0,p.2),sample Γ Q (1,p.2)),fderiv ℝ r p.2)
  let b (r : E n → ℝ) (p : ℝ × E n) := (sample Γ Q p,fderiv ℝ r p.2)
  have ha (i) : Measurable (a (q i)) :=
    ((hm.comp (measurable_const.prodMk measurable_snd)).prodMk
      (hm.comp (measurable_const.prodMk measurable_snd))).prodMk
      ((measurable_fderiv ℝ _).comp measurable_snd)
  have hb (i) : Measurable (b (q i)) :=
    hm.prodMk ((measurable_fderiv ℝ _).comp measurable_snd)
  have hf : ∀ᵐ s ∂Measure.dirac (0:ℝ), s ∈ (univ : Set ℝ) := Eventually.of_forall fun _ => trivial
  have h₁' := samples hf hJ' ((hL.prod hL).prod hB) (lhs_cont (e := e) hβ.continuousOn hφ.continuous hlu B)
    (p := a ψ) (q := fun i => a (q i)) ha
    (Eventually.of_forall fun i _ hp =>
      ⟨⟨hv ⟨left_mem_Icc.mpr zero_le_one,hp.2⟩,hv ⟨right_mem_Icc.mpr zero_le_one,hp.2⟩⟩,hmem i _⟩)
    (Eventually.of_forall fun _ => hcon.mono fun _ h => tendsto_const_nhds.prodMk_nhds h)
  have h₂' := samples (ae_restrict_mem (μ := volume) measurableSet_Icc) hJ' (hL.prod hB)
    (rhs_cont (e := e) hβ.continuousOn hφ hlu B)
    (p := b ψ) (q := fun i => b (q i)) hb
    (Eventually.of_forall fun i _ hp => ⟨hv hp,hmem i _⟩)
    (Eventually.of_forall fun _ => hcon.mono fun _ h => tendsto_const_nhds.prodMk_nhds h)
  simp only [a,integral_dirac] at h₁'
  exact tendsto_nhds_unique (h₁'.congr' (Eventually.of_forall fun i =>
    smooth hJ hU hΓ hQ hpath h₀ h₁ hₜ hβ hc hφ hs (hq i) e)) h₂'

end Weighted

end

end Dar.Gibbs
