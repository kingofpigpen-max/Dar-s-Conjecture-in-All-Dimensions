module

public import Dar.GibbsMaps
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

/-!
# A probability measure for the averaged pullback

The time variable is uniform on the unit interval from one to two.
The transverse variable has a smooth density supported in the fixed
ball allowed by the covariance estimate.
-/

open Set Metric MeasureTheory Filter
open scoped ENNReal ContDiff

namespace Dar.Gibbs
open Competitor
noncomputable section

def bump (n : ℕ) : ContDiffBump (0:E n) :=
  ⟨smallRadius n / 2,smallRadius n,half_pos (smallRadius_pos n),half_lt_self (smallRadius_pos n)⟩

def ζ (n : ℕ) : E n → ℝ := (bump n).normed volume

theorem ζ_continuous (n : ℕ) : Continuous (ζ n) := (bump n).continuous_normed

theorem ζ_smooth (n : ℕ) : ContDiff ℝ ∞ (ζ n) := (bump n).contDiff_normed

theorem ζ_nonneg (n : ℕ) (z : E n) : 0 ≤ ζ n z := (bump n).nonneg_normed z

theorem ζ_support (n : ℕ) : Function.support (ζ n) ⊆ closedBall 0 (smallRadius n) :=
  (bump n).support_normed_eq.subset.trans ball_subset_closedBall

theorem ζ_integral (n : ℕ) :
    (∫ z in closedBall 0 (smallRadius n), ζ n z) = 1 := by
  refine Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero ?_) (bump n).integral_normed
  exact fun z hz => not_ne_iff.mp fun h => hz (ζ_support n h)

def noiseMeasure (n : ℕ) : Measure (ℝ × E n) :=
  ((volume.prod volume).restrict (Icc (1:ℝ) 2 ×ˢ closedBall 0 (smallRadius n))).withDensity
    (fun p => ENNReal.ofReal (ζ n p.2))

theorem ae_noise (n : ℕ) :
    ∀ᵐ p ∂noiseMeasure n, p ∈ Icc (1:ℝ) 2 ×ˢ closedBall 0 (smallRadius n) :=
  Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (measurableSet_Icc.prod measurableSet_closedBall))

variable {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : ℝ × E n → G}

theorem noise_integral'
    (hf : IntegrableOn f (Icc (1:ℝ) 2 ×ˢ closedBall 0 (smallRadius n)) (volume.prod volume)) :
    (∫ p, f p ∂noiseMeasure n) =
      ∫ t in Icc (1:ℝ) 2, ∫ z in closedBall 0 (smallRadius n), ζ n z • f (t,z) := by
  have hi := hf.continuousOn_smul ((ζ_continuous n).comp continuous_snd).continuousOn
    (isCompact_Icc.prod (isCompact_closedBall _ _))
  unfold IntegrableOn at hi
  rw [← Measure.prod_restrict] at hi
  rw [noiseMeasure,integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun p : ℝ × E n => ENNReal.ofReal (ζ n p.2)) from
      ((ζ_continuous n).measurable.comp measurable_snd).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),← Measure.prod_restrict]
  simp only [ENNReal.toReal_ofReal (ζ_nonneg _ _)]
  exact integral_prod _ hi

theorem noise_integral
    (hf : ContinuousOn f (Icc (1:ℝ) 2 ×ˢ closedBall 0 (smallRadius n))) :
    (∫ p, f p ∂noiseMeasure n) =
      ∫ t in Icc (1:ℝ) 2, ∫ z in closedBall 0 (smallRadius n), ζ n z • f (t,z) :=
  noise_integral' (hf.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _)))

instance (n : ℕ) : IsProbabilityMeasure (noiseMeasure n) := by
  have h : (∫ _p, (1:ℝ) ∂noiseMeasure n) = 1 := by
    rw [noise_integral continuousOn_const]
    norm_num [ζ_integral,Real.volume_real_Icc]
  rw [integral_const,smul_eq_mul,mul_one,measureReal_def] at h
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp h⟩

end
end Dar.Gibbs
