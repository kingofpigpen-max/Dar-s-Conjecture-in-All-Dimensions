module

public import Dar.GibbsStrip
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Integration of the time and space derivatives

Only local smoothness near the compact strip is required. The
support condition is imposed on the scalar test function alone.
-/

open Set MeasureTheory
open scoped ContDiff

namespace Dar.Gibbs

open Competitor

noncomputable section

variable {n k : ℕ}

namespace Strip


variable {J : Set (E n)} (hJ : IsCompact J) {φ : E n → ℝ} (hφ : ContDiff ℝ ∞ φ)
  (hs : tsupport φ ⊆ J)

include hJ hφ hs in
theorem by_parts {g : E n → ℝ} (hg : ∀ y ∈ J, ContDiffAt ℝ ∞ g y) (v : E n) :
    IntegrableOn (fun y => φ y * fderiv ℝ g y v) J ∧
    IntegrableOn (fun y => fderiv ℝ φ y v * g y) J ∧
    (∫ y in J, φ y * fderiv ℝ g y v) = -(∫ y in J, fderiv ℝ φ y v * g y) := by
  have h₁ : ContinuousOn g J := fun y hy => (hg y hy).continuousAt.continuousWithinAt
  have h₂ : ContinuousOn (fun y => fderiv ℝ g y v) J := fun y hy =>
    (((hg y hy).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt
  have h₃ : Continuous (fun y => fderiv ℝ φ y v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h₄ := (hφ.continuous.continuousOn.mul h₂).integrableOn_compact (μ := volume) hJ
  have h₅ := (h₃.continuousOn.mul h₁).integrableOn_compact (μ := volume) hJ
  have h₆ := (hφ.continuous.continuousOn.mul h₁).integrableOn_compact (μ := volume) hJ
  have z₁ (x : E n) (hx : x ∉ J) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
  have z₂ (x : E n) (hx : x ∉ J) : φ x * fderiv ℝ g x v = 0 := by rw [z₁ x hx,zero_mul]
  have z₃ (x : E n) (hx : x ∉ J) : fderiv ℝ φ x v * g x = 0 := by
    rw [fderiv_of_notMem_tsupport _ (show x ∉ tsupport φ from fun h => hx (hs h)),
      _root_.zero_apply,zero_mul]
  refine ⟨h₄,h₅,?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero z₂,
    setIntegral_eq_integral_of_forall_compl_eq_zero z₃]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (h₅.integrable_of_forall_notMem_eq_zero z₃) (h₄.integrable_of_forall_notMem_eq_zero z₂)
    (h₆.integrable_of_forall_notMem_eq_zero fun x hx => by rw [Pi.mul_apply,z₁ x hx,zero_mul])
    (fun y _ => hφ.differentiable (by simp) y)
    (fun y hy => (hg _ (hs hy)).differentiableAt (by simp))

include hJ hφ in
theorem endpoints {f : D n → ℝ}
    (hf : ∀ s ∈ Icc (0:ℝ) 1, ∀ y ∈ J, ContDiffAt ℝ ∞ f (s,y)) :
    (∫ y in J, φ y * (f (1,y) - f (0,y))) =
      ∫ s in Icc (0:ℝ) 1, ∫ y in J, φ y * fderiv ℝ f (s,y) (1,0) := by
  have hd : ContinuousOn (fun p : D n => fderiv ℝ f p (1,0)) (Icc (0:ℝ) 1 ×ˢ J) := by
    intro p hp
    exact (((hf p.1 hp.1 p.2 hp.2).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt
  have hint : Integrable (Function.uncurry fun s y => φ y * fderiv ℝ f (s,y) (1,0))
      ((volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict J)) := by
    rw [Measure.prod_restrict]
    exact (((hφ.continuous.comp continuous_snd).continuousOn).mul hd).integrableOn_compact
      (isCompact_Icc.prod hJ)
  rw [integral_integral_swap hint]
  refine setIntegral_congr_fun hJ.measurableSet ?_
  intro y hy
  have hc : ContinuousOn (fun s => fderiv ℝ f (s,y) (1,0)) (Icc (0:ℝ) 1) :=
    hd.comp (continuous_id.prodMk continuous_const).continuousOn fun s h => ⟨h,hy⟩
  dsimp only
  rw [integral_const_mul,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  congr 1
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => f (s,y)) ?_
    (hc.intervalIntegrable_of_Icc (by norm_num))
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact fun s h => time_deriv ((hf s h y hy).differentiableAt (by simp))

end Strip

end

end Dar.Gibbs
