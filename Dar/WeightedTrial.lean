module

public import Dar.WeightedFlux
public import Dar.GibbsAmbient

@[expose] public section

/-!
# Testing the weighted endpoint difference uniformly in the potential
-/

open Set Metric MeasureTheory Filter
open scoped ContDiff NNReal

namespace Dar.Gibbs.Weighted
open Competitor

noncomputable section

variable {n k : ℕ} {F : E n → ℝ} {h s : ℝ} {J U D : Set (E n)}
  {Γ : E n → E n} {K L P : ℝ≥0} {φ ψ g : E n → ℝ}
  {α : E n → Form n (k+1)} {M B G : ℝ}

def trial (F : E n → ℝ) (h : ℝ) (α : E n → Form n (k+1))
    (φ ψ : E n → ℝ) (e : Fin (k+2) → E n) (J : Set (E n)) :=
  ∫ z in noiseBall n, ζ n z * (∫ y in J, φ y * ∑ i : Fin (k+2),
    (-1:ℝ)^i.val * fderiv ℝ ψ y (e i) *
      (α (flow F h z y) (fderiv ℝ (flow F h z) y ∘ e ∘ i.succAbove) - α y (e ∘ i.succAbove)))

private theorem flow_homotopy [NeZero n] (H : Potential F) (hh : 0 < h)
    (hj : IsCompact J) (ho : IsOpen U) (hΓ : LipschitzWith K Γ)
    (ht : ∀ z ∈ noiseBall n, ∀ s ∈ Icc (0:ℝ) 1, ∀ y ∈ J, Γ (mix F h s y z) ∈ U)
    (β : E n → Form n (k+1))
    (hβ : ContDiffOn ℝ ∞ β U) (hc : ∀ x ∈ U, extDeriv β x = 0)
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ J) (hψ : LipschitzWith P ψ)
    (e : Fin (k+2) → E n) :
    let α := weakPull Γ β
    ∀ᵐ z ∂volume.restrict (noiseBall n),
      (∫ y in J, φ y * ∑ i : Fin (k+2), (-1:ℝ)^i.val * fderiv ℝ ψ y (e i) *
        (α (flow F h z y) (fderiv ℝ (flow F h z) y ∘ e ∘ i.succAbove) - α y (e ∘ i.succAbove))) =
        ∫ s in Icc (0:ℝ) 1, ∫ y in J, ∑ i : Fin (k+2), (-1:ℝ)^i.val * fderiv ℝ φ y (e i) *
          ∑ j : Fin (k+1), (-1:ℝ)^j.val * fderiv ℝ ψ y ((e ∘ i.succAbove) j) *
            sweep F h s α (e ∘ i.succAbove ∘ j.succAbove) y z := by
  have hd := hΓ.ae_differentiableAt (μ:=volume)
  filter_upwards [noiseBall_ae n,H.flow_ae hh (J:=J) hd,H.path_ae hh (J:=J) hd] with z hz h₁ h₂
  exact weighted_homotopy n k hj ho hΓ (H.flow_locallyLipschitz hh z) (ht z hz)
    (ae_restrict_of_ae hd) h₁ h₂ β hβ hc φ hφ hs ψ hψ e

set_option maxHeartbeats 1000000 in
theorem trial_bound [NeZero n] (e : Fin (k+2) → E n)
    (L P : ℝ≥0) (M G B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F : E n → ℝ}, Potential F → LipschitzWith L (gradient F) →
    ∀ {h : ℝ}, h ∈ Ioc (0:ℝ) 1 → ∀ {J : Set (E n)}, IsCompact J →
    (∫ y in J, charge F h y) ≤ B → ∀ {φ ψ : E n → ℝ},
    ContDiff ℝ ∞ φ → tsupport φ ⊆ J → (∀ y ∈ J, ‖fderiv ℝ φ y‖ ≤ M) →
    LipschitzWith P ψ → ∀ {Γ : E n → E n} {K : ℝ≥0}, LipschitzWith K Γ →
    ∀ {U D : Set (E n)}, IsOpen U → MapsTo Γ D U →
    (∀ z ∈ noiseBall n, ∀ s ∈ Icc (0:ℝ) 1, ∀ y ∈ J, mix F h s y z ∈ D) →
    ∀ {β : E n → Form n (k+1)}, ContDiffOn ℝ ∞ β U → (∀ x ∈ U, extDeriv β x = 0) →
    ∀ {g : E n → ℝ}, Measurable g → (∀ x, 0 ≤ g x) → Integrable g → (∫ x, g x) ≤ G →
    (∀ᵐ x ∂volume, x ∈ D → EnergyAt F (weakPull Γ β) g x) →
      ‖trial F h (weakPull Γ β) φ ψ e J‖ ≤ C * Real.sqrt h := by
  let m := testBound M P e
  have hm : 0 ≤ m := testBound_nonneg _ _ _
  have hno : 0 ≤ noiseBound n := abs_nonneg _
  refine ⟨noiseBound n * m * cost n (speedSum L e) G B,
    mul_nonneg (mul_nonneg hno hm) (cost_nonneg n (speedSum_nonneg L e) G B),?_⟩
  intro F H hl h hh J hj hB φ ψ hφ hs hM hp Γ K hΓ U D ho hmaps ht β hβ hc g hgm hgp hg hG ha
  obtain ⟨hi,he⟩ := envelope_integral H hh hj (speedSum_nonneg L e) hgm hgp hg hG hB
  let f := fun p : (ℝ × E n) × E n => envelope F h g (speedSum L e) p.1.1 p.1.2 p.2
  let μ := (volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict J)
  let ν := volume.restrict (noiseBall n)
  have hf : Integrable f (μ.prod ν) := hi
  have hu := hf.integral_prod_right.const_mul (noiseBound n * m)
  unfold trial
  refine (norm_integral_le_of_norm_le hu ?_).trans ?_
  · filter_upwards [flow_homotopy H hh.1 hj ho hΓ
      (fun z hz s hs y hy => hmaps (ht z hz s hs y hy)) β hβ hc hφ hs hp e,
      H.path_ae hh.1 (J:=J) ha,noiseBall_ae n,hf.prod_left_ae] with z hz hza hn hz'
    rw [hz,norm_mul,Real.norm_eq_abs (ζ n z),mul_assoc]
    apply mul_le_mul (noiseBound_spec n z hn) _ (norm_nonneg _) hno
    rw [integral_prod _ hz',← integral_const_mul]
    refine norm_integral_le_of_norm_le (hz'.integral_prod_left.const_mul m) ?_
    filter_upwards [hza,positive_time,hz'.prod_right_ae] with s hsa hss hsi
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hsi.const_mul m) ?_
    filter_upwards [hsa,ae_restrict_mem hj.measurableSet,
      ae_restrict_of_ae (hl.ae_differentiableAt (μ:=volume))] with y hya hy hd
    exact flux_bound H hh.1 hl e hn hss.1 hss.2 hd hgp
      (hya (ht z hn s ⟨hss.1.le,hss.2⟩ y hy)) (hM _ hy) hp
  · rw [integral_const_mul,← integral_prod_symm f hf]
    refine (mul_le_mul_of_nonneg_left he (mul_nonneg hno hm)).trans_eq ?_
    ring

end
end Dar.Gibbs.Weighted
