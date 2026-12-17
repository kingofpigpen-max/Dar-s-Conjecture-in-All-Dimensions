module

public import Dar.GibbsAmbient
public import Dar.WeakLimit

@[expose] public section

/-!
# Components of the difference of the two forms

The integral in the perturbation vector agrees with the weak
homotopy tests. The comparison only uses the values of the input form
on the endpoints of the paths.
-/

open Set Metric MeasureTheory Filter Module TauCeti exteriorPower
open scoped RealInnerProductSpace Topology ContDiff

namespace Dar.Gibbs
open Competitor Boundary

noncomputable section

variable {n k : ℕ} {F : E n → ℝ} {h : ℝ} {J O D : Set (E n)}
  {α : E n → Form n k} {g φ : E n → ℝ}

def residual (F : E n → ℝ) (h : ℝ) (α : E n → Form n k) (w : Fin k → E n) (y : E n) :=
  ⟪ambient F h α y,ιMulti ℝ k w⟫ - α y w

def integrand (F : E n → ℝ) (h : ℝ) (α : E n → Form n k) (w : Fin k → E n)
    (y z : E n) :=
  ⟪contribution F h α y z,ιMulti ℝ k w⟫ - ζ n z * α y w

theorem integrand_eq (F : E n → ℝ) (h : ℝ) (α : E n → Form n k) (w : Fin k → E n)
    (y z : E n) :
    integrand F h α w y z = ζ n z * (α (flow F h z y) (tangent F h y z ∘ w) - α y w) := by
  rw [integrand,contribution_apply,mul_sub]

theorem form_bounded (hb : ∃ C : ℝ, ∀ x, ‖α x‖ ≤ C) (w : Fin k → E n) :
    ∃ C : ℝ, ∀ x, ‖α x w‖ ≤ C := by
  obtain ⟨C,hC⟩ := hb
  exact ⟨C * ∏ i, ‖w i‖, fun x => ((α x).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right (hC x) (by positivity))⟩

namespace Potential

variable [NeZero n] (H : Potential F) (hh : 0 < h)
include H hh

theorem residual_measurable (ha : Measurable α) (w : Fin k → E n) :
    Measurable (residual F h α w) :=
  ((show Continuous (fun v : Blade n k => ⟪v,ιMulti ℝ k w⟫) from
    continuous_id.inner continuous_const).measurable.comp
      (H.ambient_measurable hh ha)).sub (form_measurable_apply ha w)

theorem integrand_integrable (ha : Controlled F α g) (w : Fin k → E n) (hj : IsCompact J) :
    Integrable (Function.uncurry (integrand F h α w))
      ((volume.restrict J).prod (volume.restrict (noiseBall n))) := by
  obtain ⟨C,hC⟩ := form_bounded ha.bounded w
  have hi : IntegrableOn (fun x => α x w) J :=
    (integrableOn_const (C:=C) hj.measure_lt_top.ne).mono'
      (form_measurable_apply ha.measurable w).aestronglyMeasurable (ae_of_all _ hC)
  have hz := (ζ_continuous n).continuousOn.integrableOn_compact (μ:=volume) (noiseBall_compact n)
  have he : Integrable (fun p : E n × E n => ζ n p.2 * α p.1 w)
      ((volume.restrict J).prod (volume.restrict (noiseBall n))) := by
    simp_rw [mul_comm (ζ n _)]
    exact hi.mul_prod hz
  exact ((H.contribution_integrable hh ha.measurable ha.bounded hj).inner_const
    (𝕜:=ℝ) (ιMulti ℝ k w)).sub he

theorem residual_integral (ha : Controlled F α g) (w : Fin k → E n) (y : E n) :
    residual F h α w y = ∫ z in noiseBall n, integrand F h α w y z := by
  have hi := H.contribution_integrable_z hh ha.measurable ha.bounded y
  have hz := (ζ_continuous n).continuousOn.integrableOn_compact (μ:=volume) (noiseBall_compact n)
  unfold residual ambient integrand
  rw [vector_integral_inner hi,integral_sub (hi.inner_const (𝕜:=ℝ) _) (hz.mul_const _),
    integral_mul_const,show (∫ z in noiseBall n, ζ n z) = 1 from ζ_integral n,one_mul]

theorem residual_integrable (ha : Controlled F α g) (w : Fin k → E n) (hj : IsCompact J) :
    IntegrableOn (residual F h α w) J := by
  simp_rw [show residual F h α w = _ from funext (H.residual_integral hh ha w)]
  exact (H.integrand_integrable hh ha w hj).integral_prod_left

theorem test_integral (ha : Controlled F α g) (w : Fin k → E n) (hj : IsCompact J)
    (hφ : Measurable φ) {M : ℝ} (hb : ∀ y ∈ J, ‖φ y‖ ≤ M) :
    (∫ y in J, φ y * residual F h α w y) =
      ∫ z in noiseBall n, ∫ y in J, φ y * integrand F h α w y z := by
  simp_rw [H.residual_integral hh ha w,← integral_const_mul]
  apply integral_integral_swap
  apply (H.integrand_integrable hh ha w hj).bdd_mul (c:=M)
    (hφ.comp measurable_fst).aestronglyMeasurable
  rw [Measure.prod_restrict]
  exact (ae_restrict_mem (hj.measurableSet.prod (noiseBall_compact n).measurableSet)).mono
    fun p hp => hb _ hp.1

theorem residual_trial {α : E n → Form n (k+1)} (ha : Controlled F α g)
    {β : E n → Form n (k+1)} (he : EqOn α β D) (w : Fin (k+1) → E n)
    (hj : IsCompact J) (hsub : J ⊆ D) (hf : ∀ z ∈ noiseBall n, MapsTo (flow F h z) J D)
    (hφ : Continuous φ) :
    (∫ y in J, φ y * residual F h α w y) = trial F h β φ w J := by
  obtain ⟨_,hb⟩ := hj.exists_bound_of_continuousOn hφ.continuousOn
  rw [H.test_integral hh ha w hj hφ.measurable hb,trial]
  apply integral_congr_ae
  filter_upwards [noiseBall_ae n] with z hz
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hj.measurableSet,
    ae_restrict_of_ae (H.lip.choose_spec.ae_differentiableAt (μ:=volume))] with y hy hd
  rw [integrand_eq,he (hsub hy),he (hf z hz hy),H.flow_deriv hh z hd,mul_left_comm]
  rfl

end Potential
end
end Dar.Gibbs
