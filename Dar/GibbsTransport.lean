module

public import Dar.GibbsSweep
public import Dar.PathFormula

@[expose] public section

/-!
# Almost-everywhere properties along the Gibbs homotopy

At every positive time each perturbation vector is carried by an
invertible affine map. A null set may therefore be discarded along
almost every homotopy, including at the final endpoint.
-/

open Set Metric MeasureTheory Filter
open scoped ContDiff NNReal

namespace Dar.Gibbs
open Competitor

noncomputable section

variable {n k : ℕ} {F : E n → ℝ} {h s : ℝ} {J U : Set (E n)}
  {Γ : E n → E n} {K : ℝ≥0} {φ : E n → ℝ}

namespace Potential

variable [NeZero n] (H : Potential F) (hh : 0 < h)
include H hh

theorem flow_ae {p : E n → Prop} (hp : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ z ∂volume.restrict (noiseBall n), ∀ᵐ y ∂volume.restrict J, p (flow F h z y) := by
  obtain ⟨N,hN,hm,h₀⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have ht : ∀ᵐ x ∂volume, x ∈ Nᶜ := ae_iff.mpr (by simpa)
  have hc : Continuous (fun w : E n × E n => flow F h w.2 w.1) := by
    simpa only [mix_one,flow,Function.comp_apply] using H.continuous_mix hh 1
  have hs := (Measure.ae_ae_comm (μ:=volume.restrict J)
    (ν:=volume.restrict (noiseBall n)) (p:=fun y z => flow F h z y ∈ Nᶜ)
    (hc.measurable hm.compl)).mp (ae_of_all _ fun y => H.ae_flow hh y ht)
  filter_upwards [hs] with z hz
  filter_upwards [hz] with y hy
  exact by_contra fun h => hy (hN h)

theorem path_ae {p : E n → Prop} (hp : ∀ᵐ x ∂volume, p x) :
    ∀ᵐ z ∂volume.restrict (noiseBall n), ∀ᵐ s ∂volume.restrict (Icc (0:ℝ) 1),
      ∀ᵐ y ∂volume.restrict J, p (mix F h s y z) := by
  obtain ⟨N,hN,hm,h₀⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  have ht : ∀ᵐ x ∂volume, x ∈ Nᶜ := ae_iff.mpr (by simpa)
  have hc : Continuous (fun w : (ℝ × E n) × E n => mix F h w.1.1 w.1.2 w.2) :=
    (H.mix_joint hh).comp (f := fun w : (ℝ × E n) × E n => (w.1.1,w.1.2,w.2)) (by fun_prop)
  let μ := (volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict J)
  have hp' : ∀ᵐ q ∂μ, 0 < q.1 ∧ q.1 ≤ 1 :=
    (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioc)).mpr
      (positive_time.mono fun _ hs => ae_of_all _ fun _ => hs)
  have hs := (Measure.ae_ae_comm (μ:=μ) (ν:=volume.restrict (noiseBall n))
    (p:=fun q z => mix F h q.1 q.2 z ∈ Nᶜ) (hc.measurable hm.compl)).mp
      (hp'.mono fun q hq => H.ae_mix hh hq.1 q.2 ht)
  filter_upwards [hs] with z hz
  have h := Measure.ae_ae_of_ae_prod (p:=fun q => mix F h q.1 q.2 z ∈ Nᶜ) hz
  filter_upwards [h] with s hs
  filter_upwards [hs] with y hy
  exact by_contra fun h => hy (hN h)

theorem flow_locallyLipschitz (z : E n) : LocallyLipschitz (flow F h z) :=
  ((H.smooth_T hh z).of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)).locallyLipschitz.comp H.lip.choose_spec.locallyLipschitz

theorem flow_homotopy (hj : IsCompact J) (ho : IsOpen U)
    (hΓ : LipschitzWith K Γ)
    (ht : ∀ z ∈ noiseBall n, ∀ s ∈ Icc (0:ℝ) 1, ∀ y ∈ J, Γ (mix F h s y z) ∈ U)
    (β : E n → E n [⋀^Fin (k+1)]→L[ℝ] ℝ)
    (hβ : ContDiffOn ℝ ∞ β U) (hc : ∀ x ∈ U, extDeriv β x = 0)
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ J) (e : Fin (k+1) → E n) :
    let α := weakPull Γ β
    ∀ᵐ z ∂volume.restrict (noiseBall n),
      (∫ y in J, φ y * (α (flow F h z y) (fderiv ℝ (flow F h z) y ∘ e) - α y e)) =
      -(∫ s in Icc (0:ℝ) 1, ∫ y in J, ∑ i : Fin (k+1),
        (-1:ℝ)^i.val * fderiv ℝ φ y (e i) * sweep F h s α (e ∘ i.succAbove) y z) := by
  have hd := hΓ.ae_differentiableAt (μ:=volume)
  filter_upwards [noiseBall_ae n,H.flow_ae hh (J:=J) hd,H.path_ae hh (J:=J) hd] with z hz h₁ h₂
  exact weak_homotopy n k hj ho hΓ (H.flow_locallyLipschitz hh z) (ht z hz)
    (ae_restrict_of_ae hd) h₁ h₂ β hβ hc φ hφ hs e

end Potential
end
end Dar.Gibbs
