module

public import Dar.GibbsSweep

@[expose] public section

/-!
# Uniform envelopes for homotopy tests

Use a prescribed bound on the Lipschitz constants of the gradients.
Both the compact test domain and the potential may vary.
-/

open Set Metric MeasureTheory Filter
open scoped NNReal

namespace Dar.Gibbs.Weighted
open Competitor

noncomputable section

variable {n k : ℕ} {F : E n → ℝ} {h s : ℝ} {g : E n → ℝ} {J : Set (E n)}
  {y z : E n} {d G B : ℝ} {L : ℝ≥0}

def speed (L : ℝ≥0) (w : Fin k → E n) :=
  velocityConst w (max 1 L) (smallRadius n + width n)

theorem speed_nonneg (L : ℝ≥0) (w : Fin k → E n) :
    0 ≤ speed L w := velocityConst_nonneg w (le_max_left _ _) _

def cost (n : ℕ) (d G B : ℝ) :=
  (∫ s in Icc (0:ℝ) 1, (Real.sqrt s)⁻¹) *
    (transportBound n * |G| + d * windowBound n * |B|)

theorem cost_nonneg (n : ℕ) (hd : 0 ≤ d) (G B : ℝ) :
    0 ≤ cost n d G B :=
  mul_nonneg (integral_nonneg fun _ => by positivity)
    (add_nonneg (mul_nonneg (transportBound_nonneg _) (abs_nonneg _))
      (mul_nonneg (mul_nonneg hd (windowBound_nonneg _)) (abs_nonneg _)))

variable [NeZero n] (H : Potential F)
include H

set_option maxHeartbeats 800000 in
private theorem sweep_bound (hh : 0 < h) (hl : LipschitzWith L (gradient F)) {α : E n → E n [⋀^Fin (k+1)]→L[ℝ] ℝ} (w : Fin k → E n)
    (hz : ‖z‖ ≤ smallRadius n) (hs : 0 < s) (hs' : s ≤ 1)
    (hd : DifferentiableAt ℝ (gradient F) y)
    (hg : 0 ≤ g (mix F h s y z)) (ha : EnergyAt F α g (mix F h s y z)) :
    (sweep F h s α w y z)^2 ≤
      g (mix F h s y z) * (speed L w * (h/s) * segmentFactor F h s y z * charge F h y) := by
  let u := gradient F y
  let S := fderiv ℝ (gradient F) y
  let R := fderiv ℝ (gradient F) (mix F h s y z)
  let D := linearPart (flow F h z) s y
  obtain ⟨v,hv,he⟩ := H.flow_velocity hh hz y
  obtain ⟨M,hm,-,hme⟩ := H.derivative_T hh u z hz
  have hd' (x : E n) : D x = (1-s) • x + (h/s)⁻¹ • axis F h u (M (axis F h u (S x))) := by
    unfold D linearPart
    rw [H.flow_deriv hh z hd]
    change (1-s) • x + s • fderiv ℝ (T F h z) u (S x) = _
    rw [hme,_root_.smul_apply,smul_smul,inv_div,div_eq_mul_inv]
    rfl
  have hb (x : E n) : ‖fderiv ℝ (gradient F) x‖ ≤ max 1 (L : ℝ) :=
    (norm_fderiv_le_of_lipschitz ℝ hl).trans (le_max_right _ _)
  refine (ha _).trans (mul_le_mul_of_nonneg_left ?_ hg)
  rw [he]
  exact velocity_bound (H.axis_pos hh _) (positive_hessian H.convex H.diff _)
    (positive_hessian H.convex H.diff _) (le_max_left _ _) (hb _) (hb _) hh
      (le_div_iff₀ hs |>.mpr (mul_le_of_le_one_right hh.le hs')) hs.le hs' hm hd' hv w

theorem sweep_envelope (hh : 0 < h) (hl : LipschitzWith L (gradient F)) {α : E n → E n [⋀^Fin (k+1)]→L[ℝ] ℝ}
    (w : Fin k → E n) (hz : z ∈ noiseBall n) (hs : 0 < s) (hs' : s ≤ 1)
    (hd : DifferentiableAt ℝ (gradient F) y)
    (hg : 0 ≤ g (mix F h s y z)) (ha : EnergyAt F α g (mix F h s y z)) :
    ‖sweep F h s α w y z‖ ≤ envelope F h g (speed L w) s y z := by
  have hf := sweep_bound H hh hl w (noiseBall_mem hz) hs hs' hd hg ha
  exact envelope_scalar hg
    (mul_nonneg (mul_nonneg (speed_nonneg L w) (H.segmentFactor_nonneg hh hs y z))
      (H.charge_nonneg hh y)) (div_pos hh hs).le (hf.trans_eq (by ring))

set_option maxHeartbeats 800000 in
theorem envelope_integral (hh : h ∈ Ioc (0:ℝ) 1) (hj : IsCompact J) (hd : 0 ≤ d)
    (hgm : Measurable g) (hgp : ∀ x, 0 ≤ g x) (hg : Integrable g)
    (hG : (∫ x, g x) ≤ G) (hB : (∫ y in J, charge F h y) ≤ B) :
    let f := fun p : (ℝ × E n) × E n => envelope F h g d p.1.1 p.1.2 p.2
    let μ := ((volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict J)).prod
      (volume.restrict (noiseBall n))
    Integrable f μ ∧ (∫ p, f p ∂μ) ≤ Real.sqrt h * cost n d G B := by
  obtain ⟨R,_,hR⟩ := hj.isBounded.exists_pos_norm_le
  have hj' : J ⊆ closedBall 0 R := fun x hx => mem_closedBall_zero_iff.mpr (hR x hx)
  obtain ⟨_,_,hb⟩ := H.charge_bound R
  have hi := (hb J hj.measurableSet hj' h hh).1
  let C := transportBound n * |G| + d * windowBound n * |B|
  let ν := (volume.restrict J).prod (volume.restrict (noiseBall n))
  let f := fun p : ℝ × E n × E n => envelope F h g d p.1 p.2.1 p.2.2
  have hf (s) (hs : 0 < s ∧ s ≤ 1) :
      Integrable (fun p => f (s,p)) ν ∧
        (∫ p, f (s,p) ∂ν) ≤ Real.sqrt h * ((Real.sqrt s)⁻¹ * C) := by
    obtain ⟨ha,ha'⟩ := H.cover_product hh.1 hj.measurableSet hd hs.1 hs.2 hgm hgp hg hi (hB.trans (le_abs_self B))
    have he : transportBound n * (∫ x, g x) + d * windowBound n * |B| ≤ C :=
      add_le_add_left (mul_le_mul_of_nonneg_left (hG.trans (le_abs_self G))
        (transportBound_nonneg _)) _
    refine ⟨ha.const_mul (Real.sqrt (h/s)),?_⟩
    dsimp only [f,envelope]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (ha'.trans he) (Real.sqrt_nonneg _)).trans_eq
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

end
end Dar.Gibbs.Weighted
