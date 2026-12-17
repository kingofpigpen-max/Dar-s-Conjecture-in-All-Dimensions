module

public import Dar.GaussPeriods
public import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

/-!
# Positivity of boundary energy

In radial coordinates the boundary energy controls the squared norm
of a representative times a continuous positive weight. A test form
has compact support, so the reciprocal weight causes no singularity
in the Cauchy–Schwarz estimate. This gives a positive lower bound for
the infimum in every nonzero class, including when no finite-energy
representative exists.
-/

open Set MeasureTheory TauCeti Module TopologicalSpace Filter
open scoped ENNReal Manifold

namespace Dar.Vanishing

noncomputable section

section Estimate

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]

/-- Local Cauchy–Schwarz with the reciprocal weight absorbed in the
test. The constant is uniform over the representatives. -/
theorem compact_energy_estimate {D : Set X} (hD : IsCompact D)
    {w b : X → ℝ} (hw : Continuous w) (hp : ∀ u, 0 < w u) (hb : Continuous b) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (g a : X → ℝ) (x : ℝ≥0∞), x < ⊤ →
      AEStronglyMeasurable g μ →
      (∫⁻ u, ENNReal.ofReal (w u * (g u)^2) ∂μ) ≤ x →
      (∀ᵐ u ∂μ.restrict D, |a u| ≤ |b u| * |g u|) →
      ENNReal.ofReal ((∫ u in D, a u ∂μ)^2) ≤ C * x := by
  let c (u : X) := |b u| / Real.sqrt (w u)
  have hc : Continuous c := hb.abs.div hw.sqrt fun u => (Real.sqrt_pos.mpr (hp u)).ne'
  have hcl : MemLp c 2 (μ.restrict D) :=
    (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
      ((hc.pow 2).continuousOn.integrableOn_compact hD)
  refine ⟨ENNReal.ofReal (∫ u in D, (c u)^2 ∂μ), ENNReal.ofReal_lt_top,?_⟩
  intro g a x hx hg he ha
  let f (u : X) := Real.sqrt (w u) * |g u|
  have hf : AEStronglyMeasurable f (μ.restrict D) :=
    (hw.sqrt.aestronglyMeasurable.mul hg.norm).restrict
  have hsq (u : X) : f u ^ 2 = w u * g u ^ 2 := by
    unfold f
    rw [mul_pow,Real.sq_sqrt (hp u).le,sq_abs]
  have he' : (∫⁻ u in D, ENNReal.ofReal (f u ^ 2) ∂μ) ≤ x := by
    simp_rw [hsq]
    exact (setLIntegral_le_lintegral D _).trans he
  have hf₀ : (0 : X → ℝ) ≤ᵐ[μ.restrict D] fun u => f u ^ 2 :=
    Eventually.of_forall fun u => sq_nonneg _
  have hfi : Integrable (fun u => f u ^ 2) (μ.restrict D) :=
    (lintegral_ofReal_ne_top_iff_integrable (hf.pow 2) hf₀).mp (he'.trans_lt hx).ne
  have hfl : MemLp f 2 (μ.restrict D) := (memLp_two_iff_integrable_sq hf).mpr hfi
  have hpoint : ∀ᵐ u ∂μ.restrict D, ‖a u‖ ≤ c u * f u := by
    filter_upwards [ha] with u hu
    unfold c f
    rw [Real.norm_eq_abs,← mul_assoc,div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hp u)).ne']
    exact hu
  have hstep : (∫ u in D, a u ∂μ)^2 ≤
      (∫ u in D, c u ^ 2 ∂μ) * (∫ u in D, f u ^ 2 ∂μ) := by
    rw [← sq_abs,← Real.norm_eq_abs]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_of_norm_le
      (hcl.integrable_mul hfl) hpoint) 2).trans
        (sq_integral_mul_le_integral_sq_mul_integral_sq hcl hfl)
  apply (ENNReal.ofReal_le_ofReal hstep).trans
  rw [ENNReal.ofReal_mul (integral_nonneg fun _ => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hfi hf₀]
  exact mul_le_mul_of_nonneg_left he' zero_le

end Estimate

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {m : ℕ} [Fact (finrank ℝ V = m+1)]
  {k : ℕ} {K : Set V} {N : C(RadialSphere V,RadialSphere V)}
  {A : Opens (RadialSphere V)}

/-- The compact support of a complementary test form. -/
def testSupport (ψ : GaussTests N A m k) : Set (gaussDomain N A) :=
  tsupport (α := EuclideanSpace ℝ (Fin m) [⋀^Fin (m-k)]→L[ℝ] ℝ) ψ.val.val

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem isCompact_testSupport (ψ : GaussTests N A m k) : IsCompact (testSupport ψ) :=
  (mem_compactlySupportedForms (𝓡 m)).mp
    ((mem_compactlySupportedClosedForms (𝓡 m)).mp ψ.property).1

/-- Analytic data in radial coordinates. The function `size` measures
the ordinary pointwise norm of the representative. The weight in the
application includes the power of the support function difference
and a lower bound for the inverse curvature metric. -/
structure RadialEnergy (N : C(RadialSphere V,RadialSphere V)) (A : Opens (RadialSphere V))
    (hk : 1 ≤ k) (hkm : k ≤ m) (μ : Measure (gaussDomain N A))
    (E₀ : Energies (singularGroup k A)) where
  Form : Type
  size : Form → gaussDomain N A → ℝ
  wedge : Form → GaussTests N A m k → gaussDomain N A → ℝ
  weight : gaussDomain N A → ℝ
  continuous_weight : Continuous weight
  positive_weight : ∀ u, 0 < weight u
  pointwise : ∀ ψ, ∃ b : gaussDomain N A → ℝ, Continuous b ∧
    ∀ η, ∀ᵐ u ∂μ.restrict (testSupport ψ), |wedge η ψ u| ≤ |b u| * |size η u|
  representative : ∀ φ x, x ∈ E₀.K φ → x < ⊤ → ∃ η : Form,
    AEStronglyMeasurable (size η) μ ∧
    (∫⁻ u, ENNReal.ofReal (weight u * size η u ^ 2) ∂μ) ≤ x ∧
    ∀ ψ, gaussPeriods N A hk hkm φ ψ = ∫ u in testSupport ψ, wedge η ψ u ∂μ

namespace RadialEnergy

variable {hk : 1 ≤ k} {hkm : k ≤ m} {μ : Measure (gaussDomain N A)}
  [IsFiniteMeasureOnCompacts μ] {E₀ : Energies (singularGroup k A)}
  (R : RadialEnergy N A hk hkm μ E₀)

include R

/-- Uniform estimate against each compact test, simultaneously for all
classes and all representatives. -/
theorem compact_bound (ψ : GaussTests N A m k) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧ ∀ φ x, x ∈ E₀.K φ →
      ENNReal.ofReal ((gaussPeriods N A hk hkm φ ψ)^2) ≤ C * x := by
  obtain ⟨b,hb,hb'⟩ := R.pointwise ψ
  obtain ⟨C,hC,he⟩ := compact_energy_estimate (μ := μ)
    (isCompact_testSupport ψ) R.continuous_weight R.positive_weight hb
  have hpos : 0 < C + 1 := by positivity
  refine ⟨C+1,hpos,ENNReal.add_lt_top.mpr ⟨hC,ENNReal.one_lt_top⟩,?_⟩
  intro φ x hx
  rcases eq_or_lt_of_le (le_top : x ≤ ⊤) with rfl | hfin
  · rw [ENNReal.mul_top hpos.ne']
    exact le_top
  obtain ⟨η,hη,heη,hpair⟩ := R.representative φ x hx hfin
  rw [hpair ψ]
  exact (he (R.size η) (R.wedge η ψ) x hfin hη heη (hb' η)).trans
    (mul_le_mul_of_nonneg_right le_self_add zero_le)

/-- The period estimate in the statement of the energy contraction. -/
theorem period (h : IsRadialGauss K N) (hc : IsCompact K) (hv : Convex ℝ K)
    (h0 : (0 : V) ∈ interior K) (φ : Module.Dual ℝ (singularGroup k A))
    (z : singularGroup k A) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x ∈ E₀.K φ, ENNReal.ofReal ((φ z)^2) ≤ C * x := by
  refine h.period_bound hc hv h0 hk hkm E₀ ?_ φ z
  intro θ ψ
  obtain ⟨C,_,hC,hb⟩ := R.compact_bound ψ
  exact ⟨C,hC,fun x hx => hb θ x hx⟩

/-- Positivity of the least boundary energy of a nonzero class.
This implication does not require a minimizer or a finite test. -/
theorem positive (h : IsRadialGauss K N) (hc : IsCompact K) (hv : Convex ℝ K)
    (h0 : (0 : V) ∈ interior K) {φ : Module.Dual ℝ (singularGroup k A)}
    (hφ : φ ≠ 0) : 0 < sInf (E₀.K φ) := by
  have hn := (h.gaussPeriods_eq_zero_iff hc hv h0 hk hkm φ).not.mpr hφ
  obtain ⟨ψ,hψ⟩ : ∃ ψ, gaussPeriods N A hk hkm φ ψ ≠ 0 := by
    by_contra! hz
    exact hn (LinearMap.ext hz)
  obtain ⟨C,hC,hfin,hb⟩ := R.compact_bound ψ
  have hp := ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hψ)
  refine lt_of_lt_of_le (ENNReal.div_pos_iff.mpr ⟨hp.ne', hfin.ne⟩) (le_sInf ?_)
  intro x hx
  rw [ENNReal.div_le_iff hC.ne' hfin.ne,mul_comm]
  exact hb φ x hx

end RadialEnergy

end

end Dar.Vanishing
