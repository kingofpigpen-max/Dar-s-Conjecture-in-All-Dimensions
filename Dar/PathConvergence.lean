module

public import Dar.PathLimit

@[expose] public section

/-!
# Passing the homotopy identity to a limit

The two endpoint integrals are paired before taking the limit.
The interior uses the derivative convergence at almost every
intermediate time. This distinction avoids any appeal to endpoint
regularity of a statement valid only almost everywhere in time.
-/

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff NNReal

namespace Dar.Gibbs.Path
open Competitor

noncomputable section

variable {n k : ℕ} {Γ Q : E n → E n} {J U : Set (E n)}
  {γ q : ℕ → E n → E n} {K M : ℝ≥0}

def boundary (Γ Q : E n → E n) (β : Field n k) (φ : E n → ℝ)
    (e : Fin (k+1) → E n) (J : Set (E n)) :=
  ∫ y in J, ends β φ e (sample Γ Q (0,y),sample Γ Q (1,y))

def bulk (Γ Q : E n → E n) (β : Field n k) (φ : E n → ℝ)
    (e : Fin (k+1) → E n) (J : Set (E n)) :=
  ∫ s in interval, ∫ y in J, flux β φ e (sample Γ Q (s,y))

def Identity (Γ Q : E n → E n) (β : Field n k) (φ : E n → ℝ)
    (e : Fin (k+1) → E n) (J : Set (E n)) : Prop :=
  boundary Γ Q β φ e J = -bulk Γ Q β φ e J

def Converges (Γ Q : E n → E n) (γ q : ℕ → E n → E n) (s : ℝ) (y : E n) :=
  Tendsto (fun i => sample (γ i) (q i) (s,y)) atTop (𝓝 (sample Γ Q (s,y)))

namespace Limit
variable (H : Limit J U Γ Q γ q K M)
  {β : Field n k} {φ : E n → ℝ} {e : Fin (k+1) → E n}
include H

theorem tendsto_boundary (hβ : ContinuousOn β U) (hφ : Continuous φ)
    (h₀ : ∀ᵐ y ∂volume.restrict J, Converges Γ Q γ q 0 y)
    (h₁ : ∀ᵐ y ∂volume.restrict J, Converges Γ Q γ q 1 y) :
    Tendsto (fun i => boundary (γ i) (q i) β φ e J) atTop (𝓝 (boundary Γ Q β φ e J)) := by
  let : IsFiniteMeasure (volume.restrict J) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact H.compact.measure_lt_top⟩
  obtain ⟨L,hL,hU,hv⟩ := H.compact_data
  let : OpensMeasurableSpace (Data n) := inferInstance
  let : SecondCountableTopology (Data n) := inferInstance
  let f (Γ Q : E n → E n) (p : ℝ × E n) := (sample Γ Q (0,p.2),sample Γ Q (1,p.2))
  have hI : ∀ᵐ x ∂Measure.dirac (0:ℝ), x ∈ (univ : Set ℝ) :=
    Eventually.of_forall fun _ => mem_univ _
  have hm (i : ℕ) : Measurable (f (γ i) (q i)) := by
    have h := sample_measurable (H.lipΓ i).continuous (H.lipQ i).continuous
    exact (h.comp (measurable_const.prodMk measurable_snd)).prodMk
      (h.comp (measurable_const.prodMk measurable_snd))
  have hh : ∀ᶠ i in atTop, MapsTo (f (γ i) (q i)) (univ ×ˢ J) (L ×ˢ L) := by
    filter_upwards [hv] with i hi
    rintro ⟨s,y⟩ ⟨_,hy⟩
    exact ⟨hi ⟨left_mem_Icc.mpr zero_le_one,hy⟩,hi ⟨right_mem_Icc.mpr zero_le_one,hy⟩⟩
  have ht := samples hI (ae_restrict_mem H.compact.measurableSet) (hL.prod hL)
    (ends_continuous hβ hφ e hU) (q:=fun i => f (γ i) (q i)) (p:=f Γ Q)
    hm hh (Eventually.of_forall fun _ => (h₀.and h₁).mono fun _ h => h.1.prodMk_nhds h.2)
  simpa only [integral_dirac,f,boundary] using ht

theorem tendsto_bulk (hβ : ContinuousOn β U) (hφ : ContDiff ℝ ∞ φ)
    (ht : ∀ᵐ s ∂volume.restrict interval, ∀ᵐ y ∂volume.restrict J, Converges Γ Q γ q s y) :
    Tendsto (fun i => bulk (γ i) (q i) β φ e J) atTop (𝓝 (bulk Γ Q β φ e J)) := by
  let : IsFiniteMeasure (volume.restrict J) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact H.compact.measure_lt_top⟩
  let : IsFiniteMeasure (volume.restrict interval) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  obtain ⟨L,hL,hU,hv⟩ := H.compact_data
  exact samples (ae_restrict_mem measurableSet_Icc) (ae_restrict_mem H.compact.measurableSet)
    hL (flux_continuous hβ hφ e hU) (p:=sample Γ Q) (q:=fun i => sample (γ i) (q i))
    (fun i => sample_measurable (H.lipΓ i).continuous (H.lipQ i).continuous) hv ht

theorem identity (hβ : ContinuousOn β U) (hφ : ContDiff ℝ ∞ φ)
    (h₀ : ∀ᵐ y ∂volume.restrict J, Converges Γ Q γ q 0 y)
    (h₁ : ∀ᵐ y ∂volume.restrict J, Converges Γ Q γ q 1 y)
    (ht : ∀ᵐ s ∂volume.restrict interval, ∀ᵐ y ∂volume.restrict J, Converges Γ Q γ q s y)
    (he : ∀ᶠ i in atTop, Identity (γ i) (q i) β φ e J) :
    Identity Γ Q β φ e J := by
  have h := H.tendsto_boundary (e:=e) hβ hφ.continuous h₀ h₁
  exact tendsto_nhds_unique (h.congr' he) (H.tendsto_bulk hβ hφ ht).neg

end Limit

end
end Dar.Gibbs.Path
