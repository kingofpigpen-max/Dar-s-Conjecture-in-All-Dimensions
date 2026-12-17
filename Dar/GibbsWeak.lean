module

public import Dar.GibbsResidual

@[expose] public section

/-!
# Weak convergence of the ambient regularization

The velocity estimate gives convergence on smooth compactly supported
tests. The uniform square integral then permits bounded measurable
coefficients on the open test region.
-/

open Set Metric MeasureTheory Filter Module TauCeti exteriorPower
open scoped RealInnerProductSpace Topology ContDiff NNReal

namespace Dar.Gibbs
open Competitor Boundary

noncomputable section

variable {n k : ℕ} {F : E n → ℝ} {h : ℝ} {U O D : Set (E n)}
  {α : E n → Form n k} {g φ : E n → ℝ}

namespace Potential

variable [NeZero n] (H : Potential F)
include H

theorem residual_square (ha : Controlled F α g) (w : Fin k → E n)
    (hb : Bornology.IsBounded O) :
    ∃ C : ℝ, ∀ h : ℝ, 0 < h →
      IntegrableOn (fun y => (residual F h α w y)^2) O ∧
      (∫ y in O, (residual F h α w y)^2) ≤ C := by
  obtain ⟨M,hM⟩ := form_bounded ha.bounded w
  obtain ⟨L,hL⟩ := H.lip
  let C := (noiseBound n ^ 2 * ((L:ℝ)^k * ‖ιMulti ℝ k w‖^2)) *
    (2^(2*k) * windowBound n * (reverseBound n * ∫ x, g x))
  have hc : IntegrableOn (fun _ => M^2) O := integrableOn_const hb.measure_lt_top.ne
  refine ⟨2 * C + 2 * (∫ _y in O, M^2),?_⟩
  intro h hh
  obtain ⟨hi,he⟩ := H.ambient_square hh ha w (fun _ => norm_fderiv_le_of_lipschitz ℝ hL)
  let c := fun y => ⟪ambient F h α y,ιMulti ℝ k w⟫
  have hq (y : E n) : (residual F h α w y)^2 ≤ 2 * (c y)^2 + 2 * M^2 := by
    change (c y - α y w)^2 ≤ _
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (hM y) 2
    rw [Real.norm_eq_abs,sq_abs] at h₁
    nlinarith only [h₁,sq_nonneg (c y + α y w)]
  have hu : IntegrableOn (fun y => (c y)^2) O := hi.integrableOn
  have hv := (hu.const_mul (2:ℝ)).add (hc.const_mul (2:ℝ))
  have hf : IntegrableOn (fun y => residual F h α w y ^ 2) O :=
    hv.mono_nonneg ((H.residual_measurable hh ha.measurable w).pow_const _).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hq)
  refine ⟨hf,(integral_mono hf hv hq).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hu.const_mul _) (hc.const_mul _),integral_const_mul,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ((setIntegral_le_integral hi
    (ae_of_all _ fun _ => sq_nonneg _)).trans he) (by norm_num : (0:ℝ) ≤ 2)) le_rfl

set_option maxHeartbeats 900000 in
theorem residual_limit {α : E n → Form n (k+1)} (ha : Controlled F α g)
    (w : Fin (k+1) → E n) (ho : IsOpen O) (hb : Bornology.IsBounded O)
    (hd : closure O ⊆ D) {Γ : E n → E n} {K : ℝ≥0} (hΓ : LipschitzWith K Γ)
    (hu : IsOpen U) (hm : MapsTo Γ D U)
    {β : E n → Form n (k+1)} (hβ : ContDiffOn ℝ ∞ β U) (hc : ∀ x ∈ U, extDeriv β x = 0)
    (he : EqOn α (weakPull Γ β) D)
    (ht : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z ∈ noiseBall n, ∀ s ∈ Icc (0:ℝ) 1,
      ∀ y ∈ closure O, mix F h s y z ∈ D)
    {b : E n → ℝ} (hbm : Measurable b) (hbb : ∃ M : ℝ, ∀ y ∈ O, ‖b y‖ ≤ M) :
    Tendsto (fun h => ∫ y in O, b y * residual F h α w y) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hC⟩ := H.residual_square ha w hb
  have hpos : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  refine weak_limit (f := fun h => residual F h α w) ho hb
    ⟨C,hpos.mono (fun h hh => hC h hh)⟩
    (hpos.mono (fun _ hh => H.residual_measurable hh ha.measurable w))
    ?_ hbm hbb
  intro φ hφ hs
  have hj : IsCompact (tsupport φ) := (hb.subset hs).isCompact_closure.of_isClosed_subset
    (isClosed_tsupport _) subset_closure
  obtain ⟨L,-,hL⟩ := H.trial_bound hj hφ (Subset.refl _) w ha.measure ha.nonneg ha.integrable
  have hl : Tendsto (fun h : ℝ => L * Real.sqrt h) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.continuousAt (x:=(0:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi 0))).const_mul L
  apply squeeze_zero_norm' _ hl
  filter_upwards [ht,hpos,(eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with h ht' hh hh'
  have hf (z) (hz : z ∈ noiseBall n) : MapsTo (flow F h z) (tsupport φ) D := by
    intro y hy
    simpa only [mix_one,flow,Function.comp_apply] using
      ht' z hz 1 ⟨zero_le_one,le_rfl⟩ y (subset_closure (hs hy))
  have hz {S : Set (E n)} (hs' : tsupport φ ⊆ S) :
      (∫ y in S, φ y * residual F h α w y) = ∫ y, φ y * residual F h α w y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hφ₀ : φ y = 0 := by_contra fun h => hy (hs' (subset_tsupport φ h))
    rw [hφ₀,zero_mul]
  rw [hz hs,←hz (Subset.refl _),H.residual_trial hh ha he w hj
    ((hs.trans subset_closure).trans hd) hf hφ.continuous]
  apply hL h ⟨hh,hh'.le⟩ hΓ hu hm
    (fun z hz s hss y hy => ht' z hz s hss y (subset_closure (hs hy))) β hβ hc
  filter_upwards [ha.energy] with x hx hxd
  intro v
  rw [← he hxd]
  exact hx v

end Potential
end
end Dar.Gibbs
