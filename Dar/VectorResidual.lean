module

public import Dar.VectorSquare
public import Dar.VectorTest

@[expose] public section

/-!
# Uniform vector tests of the weighted residual

Choose the approximation accuracy using the common energy bound.
Only after fixing a derivative bound on the approximants do we
choose the smoothing scale.
-/

open Set MeasureTheory Filter Module TauCeti exteriorPower ConvexBody
open scoped RealInnerProductSpace Pointwise NNReal ContDiff

namespace Dar.Gibbs
open Competitor Boundary

noncomputable section

variable {n k : ℕ}

set_option maxHeartbeats 1300000 in
theorem vector_residual_bound (n k : ℕ) [NeZero n] (L P : ℝ≥0) (G B : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ M : ℝ, ∃ h₀ : ℝ, 0 < h₀ ∧
    ∀ {F : E n → ℝ}, Potential F → LipschitzWith L (gradient F) →
    ∀ {h : ℝ}, h ∈ Ioc (0:ℝ) h₀ → ∀ {J : Set (E n)}, IsCompact J →
    (∫ y in J, charge F h y) ≤ B → ∀ {ψ : E n → ℝ}, LipschitzWith P ψ →
    ∀ {Γ : E n → E n} {K : ℝ≥0}, LipschitzWith K Γ →
    ∀ {U D : Set (E n)}, IsOpen U → MapsTo Γ D U →
    (∀ z ∈ noiseBall n, ∀ s ∈ Icc (0:ℝ) 1, ∀ y ∈ J, mix F h s y z ∈ D) →
    ∀ {β : E n → Form n (k+1)}, ContDiffOn ℝ ∞ β U → (∀ x ∈ U, extDeriv β x = 0) →
    ∀ {α : E n → Form n (k+1)} {g : E n → ℝ}, Controlled F α g →
    EqOn α (weakPull Γ β) D → (∫ y, g y) ≤ G →
    ∀ (V : E n → Blade n (k+2)), Measurable V →
    ∀ f : powersetCard (Fin n) (k+2) → E n → ℝ,
    (∀ i, ContDiff ℝ ∞ (f i) ∧ tsupport (f i) ⊆ J ∧ ∀ y ∈ J, ‖fderiv ℝ (f i) y‖ ≤ M) →
    IntegrableOn (fun y => ‖V y -
      ∑ i, f i y • ιMulti_family ℝ (k+2) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis i‖^2) J →
    (∫ y in J, ‖V y -
      ∑ i, f i y • ιMulti_family ℝ (k+2) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis i‖^2) ≤ ε →
    ‖∫ y in J, ⟪insertOne (fderiv ℝ ψ y)
      (ambient F h α y - (alternatingFormEquiv (E n) (k+1)).symm (α y)),V y⟫‖ ≤ δ := by
  obtain ⟨D,hD,hb⟩ := difference_integral n (k+1) L P G
  refine ⟨(δ/2)^2 / D,by positivity,fun M => ?_⟩
  choose C hcp hC using fun i : powersetCard (Fin n) (k+2) =>
    weighted_residual_bound (k:=k) (tuple i) L P M G B
  let T := ∑ i, C i
  have ht : 0 ≤ T := Finset.sum_nonneg fun i _ => hcp i
  refine ⟨min 1 (((δ/2)/(T+1))^2),by positivity,?_⟩
  intro F H hl h hh J hj hB ψ hψ Γ K hΓ U D' ho hm hpath β hβ hc α g ha he hG V hv f hf hi hε
  obtain ⟨hu,hv'⟩ := hb H hl hh.1 hψ ha hG
  refine vector_test hj (measurable_difference H hh.1 ha ψ) hv hu
    (ιMulti_family ℝ (k+2) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)
    f (fun i => (hf i).1.continuous) hi hδ ?_ ?_
  · exact (mul_le_mul hv' hε (integral_nonneg fun _ => sq_nonneg _) hD.le).trans_eq
      (mul_div_cancel₀ _ hD.ne')
  · have hh' : h ∈ Ioc (0:ℝ) 1 := ⟨hh.1,hh.2.trans (min_le_left _ _)⟩
    refine le_trans (b:=T * Real.sqrt h) ?_ ?_
    · unfold T
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      exact hC i H hl hh' hj hB (hf i).1 (hf i).2.1 (hf i).2.2 hψ hΓ ho hm hpath hβ hc ha he hG
    · have hs : Real.sqrt h ≤ δ/2 / (T+1) :=
        (Real.sqrt_le_iff.mpr ⟨by positivity,hh.2.trans (min_le_right _ _)⟩)
      rw [mul_comm T]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (Real.sqrt_nonneg _)).trans ((le_div_iff₀ (by positivity : 0 < T+1)).mp hs)

end
end Dar.Gibbs
