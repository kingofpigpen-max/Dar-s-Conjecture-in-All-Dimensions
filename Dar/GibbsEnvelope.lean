module

public import Dar.GibbsEndpoint
public import Dar.GibbsCharge
public import Dar.GibbsSegmentIntegral

@[expose] public section

/-!
# An integrable majorant for the homotopy

For short times change variables in the base point. For the other
half of the segment change variables in the perturbation vector.
The determinant factors are integrated in the opposite order.
-/

open Set Metric MeasureTheory Filter

namespace Dar.Gibbs
open Competitor

noncomputable section

variable {n k : ℕ} {F : E n → ℝ} {h s : ℝ} {g : E n → ℝ} {J : Set (E n)}

def noiseBall (n : ℕ) := closedBall (0 : E n) (smallRadius n)

theorem noiseBall_compact (n : ℕ) : IsCompact (noiseBall n) := isCompact_closedBall _ _

theorem noiseBall_mem {z : E n} (hz : z ∈ noiseBall n) : ‖z‖ ≤ smallRadius n :=
  mem_closedBall_zero_iff.mp hz

theorem noiseBall_ae (n : ℕ) : ∀ᵐ z ∂volume.restrict (noiseBall n), z ∈ noiseBall n :=
  ae_restrict_mem (noiseBall_compact n).measurableSet

def transportBound (n : ℕ) :=
  max (volume.real (noiseBall n) * (2:ℝ)^n) (reverseBound n)

theorem transportBound_nonneg (n : ℕ) : 0 ≤ transportBound n :=
  (reverseBound_nonneg n).trans (le_max_right _ _)

theorem positive_product {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {f : X × Y → ℝ} (hm : Measurable f) (hp : ∀ w, 0 ≤ f w)
    (hi : ∀ᵐ x ∂μ, Integrable (fun y => f (x,y)) ν)
    {b : X → ℝ} (hb : Integrable b μ)
    (he : ∀ᵐ x ∂μ, (∫ y, f (x,y) ∂ν) ≤ b x) :
    Integrable f (μ.prod ν) ∧ (∫ p, f p ∂μ.prod ν) ≤ ∫ x, b x ∂μ := by
  have hm' : StronglyMeasurable (Function.uncurry fun x y => f (x,y)) := hm.stronglyMeasurable
  have hj : Integrable (fun x => ∫ y, f (x,y) ∂ν) μ :=
    hb.mono_nonneg hm'.integral_prod_right.aestronglyMeasurable
      (ae_of_all _ fun x => integral_nonneg fun y => hp _) he
  have hf : Integrable f (μ.prod ν) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨hi,?_⟩
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hp _)] using hj
  exact ⟨hf,(integral_prod _ hf).trans_le (integral_mono_ae hj hb he)⟩

def cover (F : E n → ℝ) (h : ℝ) (g : E n → ℝ) (d s : ℝ) (y z : E n) :=
  g (mix F h s y z) + d * segmentFactor F h s y z * charge F h y

namespace Potential

variable [NeZero n] (H : Potential F) (hh : 0 < h)
include H hh

theorem mix_product (hj : MeasurableSet J) (hs : 0 < s) (hs' : s ≤ 1)
    (hgm : Measurable g) (hgp : ∀ x, 0 ≤ g x) (hg : Integrable g) :
    let f := fun p : E n × E n => g (mix F h s p.1 p.2)
    let μ := (volume.restrict J).prod (volume.restrict (noiseBall n))
    Integrable f μ ∧ (∫ p, f p ∂μ) ≤ transportBound n * ∫ x, g x := by
  let f := fun p : E n × E n => g (mix F h s p.1 p.2)
  have hm : Measurable f := hgm.comp (H.continuous_mix hh s).measurable
  have hp (p) : 0 ≤ f p := hgp _
  have h₀ : 0 ≤ ∫ x, g x := integral_nonneg hgp
  rcases le_total s (1/2) with hs₁|hs₁
  · let b := (2:ℝ)^n * ∫ x, g x
    have hb : IntegrableOn (fun _ => b) (noiseBall n) :=
      integrableOn_const (noiseBall_compact n).measure_lt_top.ne
    have he (z : E n) := H.segment_integral hh (z:=z) (s:=s) (S:=J) (g:=g)
    obtain ⟨hi,hl⟩ := positive_product (hm.comp measurable_swap) (fun p => hp p.swap)
      ((noiseBall_ae n).mono (fun _ hz => (he _ (noiseBall_mem hz) ⟨hs.le,hs₁⟩ hj hgm hgp hg).1))
      hb ((noiseBall_ae n).mono (fun _ hz => (he _ (noiseBall_mem hz) ⟨hs.le,hs₁⟩ hj hgm hgp hg).2))
    refine ⟨hi.swap,?_⟩
    simp only [Function.comp_apply] at hl
    rw [integral_prod_swap] at hl
    rw [setIntegral_const,smul_eq_mul] at hl
    unfold b at hl
    rw [← mul_assoc] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h₀)
  · obtain ⟨hi,he⟩ := H.mix_integral hh hs₁ hs' hgm hgp hg
    obtain ⟨hi',he'⟩ := positive_product hm hp
      (μ:=volume.restrict J) (ν:=volume.restrict (noiseBall n))
      (ae_of_all _ fun y => (H.mix_change hh hs y hg.integrableOn).1) hi.integrableOn
      (ae_of_all _ fun _ => le_rfl)
    refine ⟨hi',he'.trans ?_⟩
    exact ((setIntegral_le_integral hi (ae_of_all _ fun _ => integral_nonneg fun _ => hgp _)).trans
      he).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h₀)

theorem mix_joint :
    Continuous (fun p : ℝ × E n × E n => mix F h p.1 p.2.1 p.2.2) := by
  have he := H.lip.choose_spec.continuous
  have hb := (H.smooth_center hh).continuous
  have ha := (H.smooth_axis hh).continuous
  unfold mix T
  fun_prop

theorem segmentFactor_joint :
    Measurable (fun p : ℝ × E n × E n => segmentFactor F h p.1 p.2.1 p.2.2) := by
  have ha : Measurable (fun p : ℝ × E n × E n => axis F h (gradient F p.2.1)) :=
    ((H.smooth_axis hh).continuous.comp H.lip.choose_spec.continuous).measurable.comp
      (measurable_fst.comp measurable_snd)
  have hb := (measurable_fderiv ℝ (gradient F)).comp (H.mix_joint hh).measurable
  have hc : Continuous (fun p : ℝ × (E n →L[ℝ] E n) × (E n →L[ℝ] E n) =>
      (1+p.1 • p.2.1.comp (p.2.2.comp p.2.1)).det) := by
    apply ContinuousLinearMap.continuous_det.comp
    fun_prop
  exact hc.measurable.comp (((measurable_const (a:=h)).div measurable_fst).inv.prodMk (ha.prodMk hb))

theorem cover_joint (hgm : Measurable g) (d : ℝ) :
    Measurable (fun p : ℝ × E n × E n => cover F h g d p.1 p.2.1 p.2.2) :=
  (hgm.comp (H.mix_joint hh).measurable).add ((measurable_const.mul (H.segmentFactor_joint hh)).mul
    ((H.charge_measurable hh).comp (measurable_fst.comp measurable_snd)))

theorem cover_nonneg (hgp : ∀ x, 0 ≤ g x) {d : ℝ} (hd : 0 ≤ d) (hs : 0 < s) (y z : E n) :
    0 ≤ cover F h g d s y z :=
  add_nonneg (hgp _) (mul_nonneg (mul_nonneg hd (H.segmentFactor_nonneg hh hs _ _))
    (H.charge_nonneg hh _))

theorem determinant_product {d C : ℝ} (hd : 0 ≤ d) (hs : 0 < s) (hs' : s ≤ 1)
    (hi : IntegrableOn (charge F h) J) (he : (∫ y in J, charge F h y) ≤ C) :
    let f := fun p : E n × E n => d * segmentFactor F h s p.1 p.2 * charge F h p.1
    let μ := (volume.restrict J).prod (volume.restrict (noiseBall n))
    Integrable f μ ∧ (∫ p, f p ∂μ) ≤ d * windowBound n * C := by
  let f := fun p : E n × E n => d * segmentFactor F h s p.1 p.2 * charge F h p.1
  have hm : Measurable f := (measurable_const.mul ((H.segmentFactor_joint hh).comp
    (measurable_const.prodMk measurable_id))).mul ((H.charge_measurable hh).comp measurable_fst)
  have hp (p) : 0 ≤ f p := mul_nonneg (mul_nonneg hd (H.segmentFactor_nonneg hh hs _ _))
    (H.charge_nonneg hh _)
  have hg (y : E n) : IntegrableOn (fun z => f (y,z)) (noiseBall n) :=
    ((H.mix_factor hh hs hs' y).1.const_mul d).mul_const (charge F h y)
  have hf (y : E n) : (∫ z in noiseBall n, f (y,z)) ≤ d * windowBound n * charge F h y := by
    dsimp only [f]
    rw [integral_mul_const,integral_const_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (H.mix_factor hh hs hs' y).2 hd) (H.charge_nonneg hh y)
  obtain ⟨hi',he'⟩ := positive_product hm hp (ν:=volume.restrict (noiseBall n))
    (μ:=volume.restrict J) (ae_of_all _ hg) (hi.const_mul (d * windowBound n)) (ae_of_all _ hf)
  rw [integral_const_mul] at he'
  exact ⟨hi',he'.trans (mul_le_mul_of_nonneg_left he (mul_nonneg hd (windowBound_nonneg _)))⟩

theorem cover_product {d C : ℝ} (hj : MeasurableSet J) (hd : 0 ≤ d)
    (hs : 0 < s) (hs' : s ≤ 1) (hgm : Measurable g) (hgp : ∀ x, 0 ≤ g x) (hg : Integrable g)
    (hi : IntegrableOn (charge F h) J) (he : (∫ y in J, charge F h y) ≤ C) :
    let f := Function.uncurry (cover F h g d s)
    let μ := (volume.restrict J).prod (volume.restrict (noiseBall n))
    Integrable f μ ∧ (∫ p, f p ∂μ) ≤ transportBound n * (∫ x, g x) + d * windowBound n * C := by
  obtain ⟨ha,ha'⟩ := H.mix_product hh hj hs hs' hgm hgp hg
  obtain ⟨hb,hb'⟩ := H.determinant_product hh hd hs hs' hi he
  exact ⟨ha.add hb,(integral_add ha hb).trans_le (add_le_add ha' hb')⟩

end Potential
end
end Dar.Gibbs
