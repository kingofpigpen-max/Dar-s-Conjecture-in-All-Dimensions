module

public import Dar.GibbsFrame
public import Dar.WeightedResidual

@[expose] public section

/-!
# Square-integrable residuals after insertion of a bounded covector
-/

open Set Metric MeasureTheory Filter Module TauCeti exteriorPower ConvexBody
open scoped RealInnerProductSpace Pointwise NNReal ContDiff

namespace Dar.Gibbs
open Competitor Boundary

noncomputable section

variable {n k : ℕ}

variable {F : E n → ℝ} {h : ℝ} {α : E n → Form n k} {g ψ : E n → ℝ}
  {L P : ℝ≥0}

def difference (F : E n → ℝ) (h : ℝ) (α : E n → Form n k) (ψ : E n → ℝ)
    (x : E n) : Blade n (k+1) :=
  insertOne (fderiv ℝ ψ x)
    (ambient F h α x - (alternatingFormEquiv (E n) k).symm (α x))

private theorem insert_bound (n k : ℕ) (P : ℝ≥0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (d : E n →L[ℝ] ℝ) (v : Blade n k), ‖d‖ ≤ P →
      ‖insertOne d v‖ ≤ B * ‖v‖ := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0 : E n →L[ℝ] ℝ) P).prod
    (isCompact_closedBall (0 : Blade n k) 1)).exists_bound_of_continuousOn
      insertOne_continuous.continuousOn
  refine ⟨|C|,abs_nonneg _,fun d v hd => ?_⟩
  let a := (alternatingFormEquiv (E n) k).toLinearMap
  let b := ContinuousLinearMap.smulRightL ℝ (E n) (Form n k) d
  let c := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (E n) ℝ (n:=k)
  let t := (alternatingFormEquiv (E n) (k+1)).symm.toLinearMap
  let D := t.comp (c.toLinearMap.comp (b.toLinearMap.comp a))
  change ‖D v‖ ≤ _
  by_cases hv : v = 0
  · simp [hv]
  have hp := norm_pos_iff.mpr hv
  have h : ‖D (‖v‖⁻¹ • v)‖ ≤ |C| :=
    (hC (d,‖v‖⁻¹ • v) ⟨mem_closedBall_zero_iff.mpr hd,
      mem_closedBall_zero_iff.mpr (by
        change ‖‖v‖⁻¹ • v‖ ≤ 1
        exact ((norm_smul_of_nonneg (inv_nonneg.mpr hp.le) v).trans (inv_mul_cancel₀ hp.ne')).le)⟩).trans (le_abs_self _)
  rw [map_smul,norm_smul_of_nonneg (by positivity),inv_mul_le_iff₀ hp,mul_comm ‖v‖] at h
  exact h

variable [NeZero n] (H : Potential F) (hh : 0 < h) (ha : Controlled F α g)

include H hh ha in
theorem measurable_difference (ψ : E n → ℝ) : Measurable (difference F h α ψ) := by
  have hm := (alternatingFormEquiv (E n) k).symm.toLinearMap.continuous_of_finiteDimensional
  exact insertOne_continuous.measurable.comp ((measurable_fderiv ℝ ψ).prodMk
    ((H.ambient_measurable hh ha.measurable).sub (hm.measurable.comp ha.measurable)))

private def componentCost (n k : ℕ) (L : ℝ≥0) :=
  ∑ _ : powersetCard (Fin n) k, 2 * (L:ℝ)^k

include H hh ha in
private theorem difference_sq (hl : LipschitzWith L (gradient F)) {x : E n}
    (hx : EnergyAt F α g x) :
    ‖ambient F h α x - (alternatingFormEquiv (E n) k).symm (α x)‖^2 ≤
      componentCost n k L * (noiseBound n ^ 2 * allowance F h g k x + g x) := by
  have hp := positive_hessian H.convex H.diff x
  have hn := H.allowance_nonneg hh k ha.nonneg x
  rw [frame_norm_sq,componentCost,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have hs := root_blade_bound hp (norm_fderiv_le_of_lipschitz ℝ hl) (tuple i)
  rw [tuple_unit,one_pow,mul_one] at hs
  have h₁ := (H.ambient_energy hh ha x (tuple i)).trans
    (mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg _) hn))
  have h₂ := (hx (tuple i)).trans (mul_le_mul_of_nonneg_left hs (ha.nonneg _))
  rw [inner_sub_left,inner_alternatingFormEquiv_symm_ιMulti]
  nlinarith only [h₁,h₂,sq_nonneg (⟪ambient F h α x,ιMulti ℝ k (tuple i)⟫ + α x (tuple i))]

theorem difference_integral (n k : ℕ) [NeZero n] (L P : ℝ≥0) (G : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : E n → ℝ}, Potential F → LipschitzWith L (gradient F) →
    ∀ {h : ℝ}, 0 < h → ∀ {ψ : E n → ℝ}, LipschitzWith P ψ →
    ∀ {α : E n → Form n k} {g : E n → ℝ}, Controlled F α g → (∫ x, g x) ≤ G →
    Integrable (fun x => ‖difference F h α ψ x‖^2) ∧
      (∫ x, ‖difference F h α ψ x‖^2) ≤ C := by
  obtain ⟨B,hB,hb⟩ := insert_bound n k P
  let M := B^2 * componentCost n k L
  have hM : 0 ≤ M := by unfold M componentCost; positivity
  let N := noiseBound n ^ 2 * (2^(2*k) * windowBound n * reverseBound n)
  have hN : 0 ≤ N := mul_nonneg (sq_nonneg _) (mul_nonneg
    (mul_nonneg (by positivity) (windowBound_nonneg _)) (reverseBound_nonneg _))
  let C := M * (N * G + G)
  refine ⟨|C|+1,by positivity,?_⟩
  intro F H hl h hh ψ hψ α g ha hG
  obtain ⟨hi,hq⟩ := H.allowance_integral hh k ha.measure ha.nonneg ha.integrable
  have hj := ((hi.const_mul (noiseBound n ^ 2)).add ha.integrable).const_mul M
  have he : ∀ᵐ x ∂volume, ‖difference F h α ψ x‖^2 ≤
      M * (noiseBound n ^ 2 * allowance F h g k x + g x) := by
    filter_upwards [ha.energy] with x hx
    refine (pow_le_pow_left₀ (norm_nonneg _) (hb _ _ (norm_fderiv_le_of_lipschitz ℝ hψ)) 2).trans ?_
    unfold M
    rw [mul_pow,mul_assoc (B^2)]
    exact mul_le_mul_of_nonneg_left (difference_sq H hh ha hl hx) (sq_nonneg _)
  have hf := hj.mono_nonneg ((measurable_difference H hh ha ψ).norm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun _ => sq_nonneg _) he
  refine ⟨hf,(integral_mono_ae hf hj he).trans ?_⟩
  rw [integral_const_mul,integral_add' (hi.const_mul _) ha.integrable,integral_const_mul]
  refine le_trans (b:=C) (mul_le_mul_of_nonneg_left (add_le_add ?_ hG) hM)
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  refine (mul_le_mul_of_nonneg_left hq (sq_nonneg _)).trans ?_
  simpa only [N,mul_assoc] using mul_le_mul_of_nonneg_left hG hN

end
end Dar.Gibbs
