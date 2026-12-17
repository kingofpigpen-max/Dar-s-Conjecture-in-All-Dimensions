module

public import Dar.GibbsEnvelope

@[expose] public section

/-!
# The integrated homotopy bound

The inverse square root of the segment parameter is integrable.
After multiplication by this weight the majorant has total integral
of order at most the square root of the regularization parameter.
-/

open Set Metric MeasureTheory Filter

namespace Dar.Gibbs
open Competitor

noncomputable section

variable {n k : ℕ} {F : E n → ℝ} {h s : ℝ} {g : E n → ℝ} {J : Set (E n)}
  {y z : E n} {d : ℝ}

def envelope (F : E n → ℝ) (h : ℝ) (g : E n → ℝ) (d s : ℝ) (y z : E n) :=
  Real.sqrt (h/s) * cover F h g d s y z

theorem positive_time : ∀ᵐ s ∂volume.restrict (Icc (0:ℝ) 1), 0 < s ∧ s ≤ 1 := by
  have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hne] with s hs hne
  exact ⟨lt_of_le_of_ne hs.1 hne.symm,hs.2⟩

theorem inv_root_integrable :
    IntegrableOn (fun s : ℝ => (Real.sqrt s)⁻¹) (Icc 0 1) := by
  refine ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' (r:=-(1/2:ℝ)) (by norm_num))).congr ?_
  filter_upwards [positive_time] with s hs
  rw [Real.sqrt_eq_rpow,Real.rpow_neg hs.1.le]

theorem envelope_scalar {a b c t : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (he : a^2 ≤ b * (t*c)) : ‖a‖ ≤ Real.sqrt t * (b+c) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt ht]
  exact he.trans ((show b * (t*c) = t * (b*c) by ring).trans_le
    (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg b,sq_nonneg c]) ht))

namespace Potential

variable [NeZero n] (H : Potential F)
include H

theorem sweep_envelope (hh : 0 < h) {α : E n → E n [⋀^Fin (k+1)]→L[ℝ] ℝ}
    (w : Fin k → E n) (hz : z ∈ noiseBall n) (hs : 0 < s) (hs' : s ≤ 1)
    (hd : DifferentiableAt ℝ (gradient F) y)
    (hg : 0 ≤ g (mix F h s y z)) (ha : EnergyAt F α g (mix F h s y z)) :
    ‖sweep F h s α w y z‖ ≤ envelope F h g (speedConst H w) s y z := by
  have hf := H.sweep_bound hh w (noiseBall_mem hz) hs hs' hd hg ha
  exact envelope_scalar hg
    (mul_nonneg (mul_nonneg (speedConst_nonneg H w) (H.segmentFactor_nonneg hh hs y z))
      (H.charge_nonneg hh y)) (div_pos hh hs).le (hf.trans_eq (by ring))

theorem envelope_nonneg (hh : 0 < h) (hgp : ∀ x, 0 ≤ g x) (hd : 0 ≤ d) (s : ℝ) (y z : E n) :
    0 ≤ envelope F h g d s y z := by
  by_cases hs : 0 < s
  · exact mul_nonneg (Real.sqrt_nonneg _) (H.cover_nonneg hh hgp hd hs y z)
  · rw [envelope,Real.sqrt_eq_zero_of_nonpos
      (div_nonpos_of_nonneg_of_nonpos hh.le (not_lt.mp hs)),zero_mul]

theorem envelope_measurable (hh : 0 < h) (hgm : Measurable g) (d : ℝ) :
    Measurable (fun p : ℝ × E n × E n => envelope F h g d p.1 p.2.1 p.2.2) :=
  (Real.continuous_sqrt.measurable.comp (measurable_const.div measurable_fst)).mul
    (H.cover_joint hh hgm d)

set_option maxHeartbeats 800000 in
theorem envelope_integral (hj : IsCompact J) (hd : 0 ≤ d)
    (hgm : Measurable g) (hgp : ∀ x, 0 ≤ g x) (hg : Integrable g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1,
      let f := fun p : (ℝ × E n) × E n => envelope F h g d p.1.1 p.1.2 p.2
      let μ := ((volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict J)).prod
        (volume.restrict (noiseBall n))
      Integrable f μ ∧ (∫ p, f p ∂μ) ≤ Real.sqrt h * C := by
  obtain ⟨R,_,hR⟩ := hj.isBounded.exists_pos_norm_le
  have hj' : J ⊆ closedBall 0 R := fun x hx => mem_closedBall_zero_iff.mpr (hR x hx)
  obtain ⟨B,hB,hb⟩ := H.charge_bound R
  let C := transportBound n * (∫ x, g x) + d * windowBound n * B
  have hC : 0 ≤ C := add_nonneg (mul_nonneg (transportBound_nonneg _)
    (integral_nonneg hgp)) (mul_nonneg (mul_nonneg hd (windowBound_nonneg _)) hB.le)
  refine ⟨(∫ s in Icc (0:ℝ) 1, (Real.sqrt s)⁻¹) * C,
    mul_nonneg (integral_nonneg fun _ => by positivity) hC,?_⟩
  intro h hh
  obtain ⟨hi,he⟩ := hb J hj.measurableSet hj' h hh
  let ν := (volume.restrict J).prod (volume.restrict (noiseBall n))
  let f := fun p : ℝ × E n × E n => envelope F h g d p.1 p.2.1 p.2.2
  have hf (s) (hs : 0 < s ∧ s ≤ 1) :
      Integrable (fun p => f (s,p)) ν ∧
        (∫ p, f (s,p) ∂ν) ≤ Real.sqrt h * ((Real.sqrt s)⁻¹ * C) := by
    obtain ⟨ha,ha'⟩ := H.cover_product hh.1 hj.measurableSet hd hs.1 hs.2 hgm hgp hg hi he
    refine ⟨ha.const_mul (Real.sqrt (h/s)),?_⟩
    dsimp only [f,envelope]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left ha' (Real.sqrt_nonneg _)).trans_eq
      (by rw [Real.sqrt_div hh.1.le,div_eq_mul_inv,mul_assoc])
  obtain ⟨hf₁,hf₂⟩ := positive_product (H.envelope_measurable hh.1 hgm d)
    (fun _ => H.envelope_nonneg hh.1 hgp hd _ _ _) (ν:=ν)
    (positive_time.mono fun s hs => (hf s hs).1)
    ((inv_root_integrable.mul_const C).const_mul (Real.sqrt h))
    (positive_time.mono fun s hs => (hf s hs).2)
  have hp := measurePreserving_prodAssoc (volume.restrict (Icc (0:ℝ) 1)) (volume.restrict J)
    (volume.restrict (noiseBall n))
  refine ⟨(hp.integrable_comp hf₁.aestronglyMeasurable).mpr hf₁,
    (hp.integral_comp' f).trans_le ?_⟩
  rw [integral_const_mul,integral_mul_const] at hf₂
  exact hf₂

end Potential
end
end Dar.Gibbs
