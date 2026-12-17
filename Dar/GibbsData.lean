module

public import Dar.GibbsField
public import Dar.GibbsTest

@[expose] public section

/-!
# Bounded measurable forms and the pullback along the gradient

For fixed regularization parameter the derivative of the Gibbs map
is locally bounded, uniformly in the perturbation vector. This gives
ordinary Bochner integrals before the uniform energy bounds are used.
-/

open Set Metric MeasureTheory Filter Module TauCeti exteriorPower
open scoped ContDiff RealInnerProductSpace

namespace Dar.Gibbs
open Competitor Boundary

noncomputable section

abbrev Form (n k : ℕ) := E n [⋀^Fin k]→L[ℝ] ℝ

scoped instance formMeasurable (n k : ℕ) : MeasurableSpace (Form n k) := borel _
scoped instance formBorel (n k : ℕ) : BorelSpace (Form n k) := ⟨rfl⟩
scoped instance bladeMeasurable (n k : ℕ) : MeasurableSpace (Blade n k) := borel _
scoped instance bladeBorel (n k : ℕ) : BorelSpace (Blade n k) := ⟨rfl⟩

variable {n k : ℕ} {F : E n → ℝ} {h : ℝ} {J : Set (E n)}
  {α : E n → Form n k} {g : E n → ℝ}

structure Controlled (F : E n → ℝ) (α : E n → Form n k) (g : E n → ℝ) : Prop where
  measurable : Measurable α
  bounded : ∃ C : ℝ, ∀ x, ‖α x‖ ≤ C
  measure : Measurable g
  nonneg : ∀ x, 0 ≤ g x
  integrable : Integrable g
  energy : ∀ᵐ x ∂volume, EnergyAt F α g x

def pullVector (a : Form n k) (D : E n →L[ℝ] E n) : Blade n k :=
  (alternatingFormEquiv (E n) k).symm (a.compContinuousLinearMap D)

theorem pullVector_continuous :
    Continuous (fun p : Form n k × (E n →L[ℝ] E n) => pullVector p.1 p.2) := by
  apply (alternatingFormEquiv (E n) k).symm.toLinearMap.continuous_of_finiteDimensional.comp
  exact continuous_iff_continuousAt.mpr fun p =>
    (ContinuousAlternatingMap.hasStrictFDerivAt_compContinuousLinearMap p).continuousAt

theorem pullVector_bound (a : Form n k) (D : E n →L[ℝ] E n) :
    ‖pullVector a D‖ ≤
      ‖(alternatingFormEquiv (E n) k).symm.toLinearMap.toContinuousLinearMap‖ * (‖a‖ * ‖D‖^k) := by
  have he : ‖a.compContinuousLinearMap D‖ ≤ ‖a‖ * ‖D‖^k := by
    simpa only [Fintype.card_fin] using a.norm_compContinuousLinearMap_le D
  exact (((alternatingFormEquiv (E n) k).symm.toLinearMap.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left he (norm_nonneg _)))

theorem pullVector_apply (a : Form n k) (D : E n →L[ℝ] E n) (e : Fin k → E n) :
    ⟪pullVector a D,ιMulti ℝ k e⟫ = a (D ∘ e) :=
  inner_alternatingFormEquiv_symm_ιMulti _ _

theorem measurable_pullVector {X : Type*} [MeasurableSpace X]
    {a : X → Form n k} {D : X → E n →L[ℝ] E n}
    (ha : Measurable a) (hD : Measurable D) :
    Measurable (fun x => pullVector (a x) (D x)) :=
  pullVector_continuous.measurable.comp (ha.prodMk hD)

theorem form_measurable_apply (ha : Measurable α) (w : Fin k → E n) :
    Measurable (fun y => α y w) :=
  (show Continuous (fun a : Form n k => a w) from continuous_id.eval continuous_const).measurable.comp ha

def tangent (F : E n → ℝ) (h : ℝ) (y z : E n) :=
  (fderiv ℝ (T F h z) (gradient F y)).comp (fderiv ℝ (gradient F) y)

def contribution (F : E n → ℝ) (h : ℝ) (α : E n → Form n k) (y z : E n) :=
  ζ n z • pullVector (α (flow F h z y)) (tangent F h y z)

def ambient (F : E n → ℝ) (h : ℝ) (α : E n → Form n k) (y : E n) : Blade n k :=
  ∫ z in noiseBall n, contribution F h α y z

namespace Potential

variable [NeZero n] (H : Potential F) (hh : 0 < h)
include H hh

theorem T_deriv_joint :
    Continuous (fun p : E n × E n => fderiv ℝ (T F h p.2) (gradient F p.1)) := by
  let f := fun p : E n × E n => T F h p.2 p.1
  let I := ContinuousLinearMap.inl ℝ (E n) (E n)
  have hf : ContDiff ℝ ∞ f := by
    have h₁ := H.smooth_center hh
    have h₂ := H.smooth_axis hh
    unfold f T
    fun_prop
  have he (z u : E n) : fderiv ℝ (T F h z) u = (fderiv ℝ f (u,z)).comp I := by
    have hi : HasFDerivAt (fun v : E n => (v,z)) I u :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    have hd : HasFDerivAt f (fderiv ℝ f (u,z)) (u,z) :=
      (hf.differentiable (by simp) _).hasFDerivAt
    exact (hd.comp u hi).fderiv
  simp_rw [he]
  exact ((hf.continuous_fderiv (by simp)).comp
    ((H.lip.choose_spec.continuous.comp continuous_fst).prodMk continuous_snd)).clm_comp
      continuous_const

theorem tangent_measurable :
    Measurable (Function.uncurry (tangent F h)) := by
  have hc : Continuous (fun p : (E n →L[ℝ] E n) × (E n →L[ℝ] E n) => p.1.comp p.2) :=
    continuous_fst.clm_comp continuous_snd
  exact hc.measurable.comp ((H.T_deriv_joint hh).measurable.prodMk
    ((measurable_fderiv ℝ (gradient F)).comp measurable_fst))

theorem contribution_measurable (ha : Measurable α) :
    Measurable (Function.uncurry (contribution F h α)) := by
  have hc : Continuous (fun w : E n × E n => flow F h w.2 w.1) := by
    simpa only [mix_one,flow,Function.comp_apply] using H.continuous_mix hh 1
  exact ((ζ_continuous n).measurable.comp measurable_snd).smul
    (measurable_pullVector (ha.comp hc.measurable) (H.tangent_measurable hh))

theorem ambient_measurable (ha : Measurable α) : Measurable (ambient F h α) :=
  (H.contribution_measurable hh ha).stronglyMeasurable.integral_prod_right.measurable

theorem contribution_bound (ha : ∃ C : ℝ, ∀ x, ‖α x‖ ≤ C) (hj : IsCompact J) :
    ∃ D : ℝ, ∀ y ∈ J, ∀ z ∈ noiseBall n, ‖contribution F h α y z‖ ≤ D := by
  obtain ⟨C,hC⟩ := ha
  obtain ⟨L,hL⟩ := (hj.prod (noiseBall_compact n)).exists_bound_of_continuousOn
    (H.T_deriv_joint hh).continuousOn
  obtain ⟨M,hM⟩ := (noiseBall_compact n).exists_bound_of_continuousOn (ζ_continuous n).continuousOn
  let R := (H.lip.choose : ℝ)
  refine ⟨M * (‖(alternatingFormEquiv (E n) k).symm.toLinearMap.toContinuousLinearMap‖ *
    (C * (L*R)^k)),?_⟩
  intro y hy z hz
  have he : ‖tangent F h y z‖ ≤ L * R :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hL (y,z) ⟨hy,hz⟩) (norm_fderiv_le_of_lipschitz ℝ H.lip.choose_spec)
        (norm_nonneg _) ((norm_nonneg _).trans (hL (y,z) ⟨hy,hz⟩)))
  rw [contribution,norm_smul]
  apply mul_le_mul (hM _ hz) _ (norm_nonneg _) ((norm_nonneg _).trans (hM _ hz))
  exact (pullVector_bound _ _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (hC _) (pow_le_pow_left₀ (norm_nonneg _) he _)
      (by positivity) ((norm_nonneg _).trans (hC y))) (norm_nonneg (alternatingFormEquiv (E n) k).symm.toLinearMap.toContinuousLinearMap))

theorem contribution_integrable (ha : Measurable α)
    (hb : ∃ C : ℝ, ∀ x, ‖α x‖ ≤ C) (hj : IsCompact J) :
    Integrable (Function.uncurry (contribution F h α))
      ((volume.restrict J).prod (volume.restrict (noiseBall n))) := by
  obtain ⟨D,hD⟩ := H.contribution_bound hh hb hj
  rw [Measure.prod_restrict]
  refine (integrableOn_const (hj.prod (noiseBall_compact n)).measure_lt_top.ne
    (C:=D)).mono' (H.contribution_measurable hh ha).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (hj.measurableSet.prod (noiseBall_compact n).measurableSet)]
    with p hp using hD p.1 hp.1 p.2 hp.2

set_option maxHeartbeats 700000 in
theorem contribution_integrable_z (ha : Measurable α)
    (hb : ∃ C : ℝ, ∀ x, ‖α x‖ ≤ C) (y : E n) :
    IntegrableOn (contribution F h α y) (noiseBall n) := by
  obtain ⟨D,hD⟩ := H.contribution_bound hh hb (isCompact_singleton (x:=y))
  have hm : Measurable (contribution F h α y) :=
    (H.contribution_measurable hh ha).comp (f:=fun z : E n => (y,z))
      (measurable_const.prodMk measurable_id)
  have hD' : IntegrableOn (fun _ : E n => D) (noiseBall n) :=
    integrableOn_const (noiseBall_compact n).measure_lt_top.ne
  exact hD'.mono' hm.aestronglyMeasurable
    ((noiseBall_ae n).mono fun _ hz => hD y (mem_singleton y) _ hz)

end Potential
end
end Dar.Gibbs
