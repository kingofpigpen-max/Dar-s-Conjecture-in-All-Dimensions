module

public import Dar.PowerGapResolvent
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation

@[expose] public section

/-!
# Passing from resolvents to powers

The integral is taken in the real numbers after expanding each
quadratic form in its own orthonormal eigenbasis. No common
eigenbasis for the two operators is assumed.
-/

open MeasureTheory LinearMap Set Real
open scoped RealInnerProductSpace

namespace Dar.PowerGap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {A B : V →ₗ[ℝ] V} {p : ℝ}

noncomputable def power (hA : A.IsPositive) (p : ℝ) (x : V) : ℝ :=
  eval hA (fun t => t^p) x

private noncomputable def kernel (hA : A.IsPositive) (p : ℝ) (v : V) (t : ℝ) :=
  eval hA (rpowIntegrand₀₁ p t) v

private theorem kernel_eq (hA : A.IsPositive) (p : ℝ) (v : V) (t : ℝ) :
    kernel hA p v t = t^p * (t⁻¹ * ‖v‖^2 - resolvent hA t v) := by
  rw [kernel,resolvent,← (basis hA).sum_sq_inner_left v]
  unfold eval
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold rpowIntegrand₀₁
  ring

private theorem power_integral (hA : A.IsPositive) {μ : Measure ℝ}
    (hμ : ∀ x ∈ Ici 0, IntegrableOn (fun t => rpowIntegrand₀₁ p t x) (Ioi 0) μ ∧
      x ^ p = ∫ t in Ioi 0, rpowIntegrand₀₁ p t x ∂μ) (v : V) :
    IntegrableOn (kernel hA p v) (Ioi 0) μ ∧
      power hA p v = ∫ t in Ioi 0, kernel hA p v t ∂μ := by
  let f (i : Fin (Module.finrank ℝ V)) (t : ℝ) :=
    ⟪v,basis hA i⟫^2 * rpowIntegrand₀₁ p t (eig hA i)
  have hf (i) (_ : i ∈ Finset.univ) : Integrable (f i) (μ.restrict (Ioi 0)) :=
    ((hμ _ (eig_nonneg hA i)).1.integrable).const_mul _
  refine ⟨integrable_finsetSum _ hf,?_⟩
  change power hA p v = ∫ t in Ioi 0, ∑ i, f i t ∂μ
  rw [integral_finsetSum _ hf,power,eval]
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  rw [integral_const_mul,← (hμ _ (eig_nonneg hA i)).2]

theorem power_gain (hA : A.IsPositive) (hB : B.IsPositive) (hp : p ∈ Ioo 0 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {v : V}
    (hle : ∀ t : ℝ, 0 < t →
      (t+b)⁻¹ - (t+a)⁻¹ ≤ resolvent hB t v - resolvent hA t v) :
    a^p - b^p ≤ power hA p v - power hB p v := by
  obtain ⟨μ,hμ⟩ := exists_measure_rpow_eq_integral_rpowIntegrand₀₁ hp
  obtain ⟨hiA,hA'⟩ := power_integral hA hμ v
  obtain ⟨hiB,hB'⟩ := power_integral hB hμ v
  obtain ⟨hia,ha'⟩ := hμ a ha
  obtain ⟨hib,hb'⟩ := hμ b hb
  rw [ha',hb',hA',hB',← integral_sub hia.integrable hib.integrable,
    ← integral_sub hiA.integrable hiB.integrable]
  apply integral_mono_ae (hia.integrable.sub hib.integrable) (hiA.integrable.sub hiB.integrable)
  filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  simp only [Pi.sub_apply,kernel_eq,rpowIntegrand₀₁]
  linarith only [mul_le_mul_of_nonneg_left (hle t ht) (Real.rpow_nonneg ht.out.le p)]

theorem power_mono (hA : A.IsPositive) (hB : B.IsPositive) (hp : p ∈ Ioo 0 1)
    (hle : ∀ x, ⟪B x,x⟫ ≤ ⟪A x,x⟫) (v : V) :
    power hB p v ≤ power hA p v := by
  have hh := power_gain hA hB hp (a := 0) (b := 0) le_rfl le_rfl (v := v)
    (fun _ ht => by rw [sub_self]; exact sub_nonneg.mpr (resolvent_mono hA hB hle ht v))
  exact sub_nonneg.mp ((sub_self _).symm.le.trans hh)

end Dar.PowerGap
