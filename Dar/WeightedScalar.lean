module

public import Dar.WeightedData

@[expose] public section

/-!
# Approximation of a scalar Lipschitz weight
-/

open Set MeasureTheory Filter Topology Metric
open scoped ContDiff NNReal

namespace Dar.Gibbs
open Competitor

noncomputable section

namespace Weighted

variable {n k : ℕ}
open Dar.Gibbs.Path

variable {Γ Q : E n → E n} {J U : Set (E n)} {K : ℝ≥0}
  {β : Field n k} {φ ψ : E n → ℝ} {e : Fin (k+2) → E n}
  {L : Set (Data n)}


open scoped RealInnerProductSpace

theorem smooth_scalar (hψ : LipschitzWith K ψ) :
    ∃ (q : ℕ → E n → ℝ) (M : ℝ≥0), (∀ i, ContDiff ℝ ∞ (q i)) ∧
      (∀ i, LipschitzWith M (q i)) ∧ ∀ᵐ y ∂volume,
        Tendsto (fun i => fderiv ℝ (q i) y) atTop (𝓝 (fderiv ℝ ψ y)) := by
  rcases subsingleton_or_nontrivial (E n) with h|h
  · have hs : ContDiff ℝ ∞ ψ := by
      rw [show ψ = (fun _ => ψ 0) from funext fun _ => congrArg ψ (Subsingleton.elim _ _)]
      exact contDiff_const
    exact ⟨fun _ => ψ,K,fun _ => hs,fun _ => hψ,Eventually.of_forall fun _ => tendsto_const_nhds⟩
  obtain ⟨u,hu⟩ := (NormedSpace.sphere_nonempty (x := (0 : E n))).mpr zero_le_one
  let A : ℝ →L[ℝ] E n := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  let B : E n →L[ℝ] ℝ := innerSL ℝ u
  have hi : B ∘ (A ∘ ψ) = ψ := by
    ext x
    change ⟪u,ψ x • u⟫ = ψ x
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp hu,one_pow,mul_one]
  obtain ⟨f,hf,hfl,-,hfd⟩ := smooth_lip (A.lipschitzWith.comp hψ)
  refine ⟨fun i => B ∘ f i,_,fun i => B.contDiff.comp (hf i),
    fun i => B.lipschitzWith.comp (hfl i),?_⟩
  filter_upwards [hψ.ae_differentiableAt (μ := volume)] with y hy
  have hd := A.differentiableAt.comp y hy
  have he : fderiv ℝ ψ y = B.comp (fderiv ℝ (A ∘ ψ) y) := by
    exact (congrArg (fun f => fderiv ℝ f y) hi.symm).trans (B.hasFDerivAt.comp y hd.hasFDerivAt).fderiv
  rw [he]
  have hc : Continuous (fun T : E n →L[ℝ] E n => B.comp T) :=
    continuous_const.clm_comp continuous_id
  refine (hc.continuousAt.tendsto.comp (hfd y hd)).congr' (Eventually.of_forall fun i => ?_)
  exact (B.hasFDerivAt.comp y ((hf i).differentiable (by simp) y).hasFDerivAt).fderiv.symm

end Weighted

end

end Dar.Gibbs
