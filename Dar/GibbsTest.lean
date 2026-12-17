module

public import Dar.GibbsTransport
public import Dar.GibbsNoise

@[expose] public section

/-!
# Testing the averaged homotopy

For a compactly supported smooth test the difference between the two
endpoints is bounded by a constant times the square root of the
regularization parameter. The constant only uses the integral of the
energy, the support of the test, and its first derivatives.
-/

open Set Metric MeasureTheory Filter
open scoped ContDiff NNReal

namespace Dar.Gibbs
open Competitor

noncomputable section

variable {n k : ℕ} {F : E n → ℝ} {h s : ℝ} {J U D : Set (E n)}
  {Γ : E n → E n} {K : ℝ≥0} {φ g : E n → ℝ}
  {α : E n → E n [⋀^Fin (k+1)]→L[ℝ] ℝ}

def speedSum (H : Potential F) (e : Fin (k+1) → E n) :=
  ∑ i : Fin (k+1), speedConst H (e ∘ i.succAbove)

theorem speedSum_nonneg (H : Potential F) (e : Fin (k+1) → E n) :
    0 ≤ speedSum H e := Finset.sum_nonneg fun _ _ => speedConst_nonneg _ _

def derivativeSum (φ : E n → ℝ) (e : Fin (k+1) → E n) (y : E n) :=
  ∑ i : Fin (k+1), ‖fderiv ℝ φ y (e i)‖

def trial (F : E n → ℝ) (h : ℝ)
    (α : E n → E n [⋀^Fin (k+1)]→L[ℝ] ℝ)
    (φ : E n → ℝ) (e : Fin (k+1) → E n) (J : Set (E n)) :=
  ∫ z in noiseBall n, ζ n z * (∫ y in J, φ y *
    (α (flow F h z y) (fderiv ℝ (flow F h z) y ∘ e) - α y e))

namespace Potential

variable [NeZero n] (H : Potential F)
include H

theorem flux_bound (hh : 0 < h) (e : Fin (k+1) → E n) {z y : E n}
    (hz : z ∈ noiseBall n) (hs : 0 < s) (hs' : s ≤ 1)
    (hd : DifferentiableAt ℝ (gradient F) y) (hgp : ∀ x, 0 ≤ g x)
    (ha : EnergyAt F α g (mix F h s y z)) {M : ℝ} (hm : derivativeSum φ e y ≤ M) :
    ‖∑ i : Fin (k+1), (-1:ℝ)^i.val * fderiv ℝ φ y (e i) *
      sweep F h s α (e ∘ i.succAbove) y z‖ ≤
        M * envelope F h g (speedSum H e) s y z := by
  have he := H.envelope_nonneg hh hgp (speedSum_nonneg H e) s y z
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hm he))
  unfold derivativeSum
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (H.sweep_envelope hh _ hz hs hs' hd (hgp _) ha).trans ?_
  have hconst : speedConst H (e ∘ i.succAbove) ≤ speedSum H e :=
    Finset.single_le_sum (f:=fun j : Fin (k+1) => speedConst H (e ∘ j.succAbove))
      (fun _ _ => speedConst_nonneg _ _) (Finset.mem_univ i)
  have hp := H.segmentFactor_nonneg hh hs y z
  have hq := H.charge_nonneg hh y
  unfold envelope cover
  gcongr

set_option maxHeartbeats 1000000 in
theorem trial_bound (hj : IsCompact J) (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ J)
    (e : Fin (k+1) → E n) (hgm : Measurable g) (hgp : ∀ x, 0 ≤ g x) (hg : Integrable g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1,
    ∀ {Γ : E n → E n} {K : ℝ≥0}, LipschitzWith K Γ →
    ∀ {U D : Set (E n)}, IsOpen U → MapsTo Γ D U →
    (∀ z ∈ noiseBall n, ∀ s ∈ Icc (0:ℝ) 1, ∀ y ∈ J, mix F h s y z ∈ D) →
    ∀ β : E n → E n [⋀^Fin (k+1)]→L[ℝ] ℝ,
    ContDiffOn ℝ ∞ β U → (∀ x ∈ U, extDeriv β x = 0) →
    (∀ᵐ x ∂volume, x ∈ D → EnergyAt F (weakPull Γ β) g x) →
      ‖trial F h (weakPull Γ β) φ e J‖ ≤ C * Real.sqrt h := by
  obtain ⟨C,hC,hE⟩ := H.envelope_integral hj (speedSum_nonneg H e) hgm hgp hg
  obtain ⟨M,hM⟩ := hj.exists_bound_of_continuousOn
    (f:=derivativeSum φ e) (by
      have hd := hφ.continuous_fderiv (by simp)
      unfold derivativeSum
      fun_prop)
  obtain ⟨L,hL⟩ := (noiseBall_compact n).exists_bound_of_continuousOn
    (ζ_continuous n).continuousOn
  refine ⟨|L| * |M| * C,mul_nonneg (by positivity) hC,?_⟩
  intro h hh Γ K hΓ U D ho hm ht β hβ hc ha
  obtain ⟨hi,he⟩ := hE h hh
  let f := fun p : (ℝ × E n) × E n => envelope F h g (speedSum H e) p.1.1 p.1.2 p.2
  let μ := (volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict J)
  let ν := volume.restrict (noiseBall n)
  have hf : Integrable f (μ.prod ν) := hi
  have hu := (hf.integral_prod_right.const_mul (|L| * |M|))
  unfold trial
  refine (norm_integral_le_of_norm_le hu ?_).trans ?_
  · filter_upwards [H.flow_homotopy hh.1 hj ho hΓ
      (fun z hz s hs y hy => hm (ht z hz s hs y hy)) β hβ hc hφ hs e,
      H.path_ae hh.1 (J:=J) ha,noiseBall_ae n,hf.prod_left_ae] with z hz hza hn hz'
    rw [hz,norm_mul,norm_neg,mul_assoc]
    apply mul_le_mul ((hL _ hn).trans (le_abs_self _)) _ (norm_nonneg _) (abs_nonneg _)
    rw [integral_prod _ hz',← integral_const_mul]
    refine norm_integral_le_of_norm_le (hz'.integral_prod_left.const_mul |M|) ?_
    filter_upwards [hza,positive_time,hz'.prod_right_ae] with s hsa hss hsi
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hsi.const_mul |M|) ?_
    filter_upwards [hsa,ae_restrict_mem hj.measurableSet,
      ae_restrict_of_ae (H.lip.choose_spec.ae_differentiableAt (μ:=volume))] with y hya hy hd
    have hb : derivativeSum φ e y ≤ |M| :=
      (Real.le_norm_self _).trans ((hM _ hy).trans (le_abs_self _))
    exact H.flux_bound hh.1 e hn hss.1 hss.2 hd hgp (hya (ht z hn s ⟨hss.1.le,hss.2⟩ y hy)) hb
  · rw [integral_const_mul,← integral_prod_symm f hf]
    refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
    ring

end Potential
end
end Dar.Gibbs
