module

public import Dar.MixedRiesz

@[expose] public section

/-!
# The two blocks of the Hessian

If the pure second derivatives in each of two complementary
orthogonal blocks tend to zero in the first moment, a bounded
second moment for a mixed derivative forces it to tend to zero
in the three-halves norm.
-/

open MeasureTheory Set Filter Topology TauCeti SchwartzMap
open scoped ENNReal NNReal SchwartzMap LineDeriv Laplacian

namespace Dar.MixedDerivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι J : Type*} [Fintype J] {L : Filter ι}

theorem commute (v w : E) (u : Lp ℂ 2 (volume : Measure E)) :
    rieszTransform ℂ v (rieszTransform ℂ w u) =
      rieszTransform ℂ w (rieszTransform ℂ v u) := by
  have he : hessianSymbolLp v w = hessianSymbolLp w v := by
    apply Lp.ext
    filter_upwards [coeFn_hessianSymbolLp v w,coeFn_hessianSymbolLp w v] with x hv hw
    rw [hv,hw,hessianSymbol_apply,hessianSymbol_apply,mul_comm]
  rw [rieszTransform_rieszTransform_apply,rieszTransform_rieszTransform_apply,he]

noncomputable def entry (v w : E) (u : 𝓢(E, ℂ)) : Lp ℂ 2 (volume : Measure E) :=
  (∂_{v} (∂_{w} u)).toLp 2

theorem switch (v w z : E) (u : 𝓢(E, ℂ)) :
    rieszTransform ℂ z (entry v w u) = rieszTransform ℂ v (entry z w u) := by
  simp only [entry,toLp_lineDerivOp_lineDerivOp_eq_neg_rieszTransform,map_neg]
  rw [commute z v]

theorem blocks [Nontrivial E] (b : OrthonormalBasis J ℝ E) (v w : E)
    (u : ι → 𝓢(E, ℂ)) {M : ℝ} (hu : ∀ i, ‖entry v w (u i)‖ ≤ M)
    (h : ∀ j, Tendsto (fun i => ∫⁻ x, ‖entry (b j) v (u i) x‖ₑ) L (𝓝 0) ∨
      Tendsto (fun i => ∫⁻ x, ‖entry (b j) w (u i) x‖ₑ) L (𝓝 0)) :
    Tendsto (fun i => eLpNorm (entry v w (u i)) (3/2) volume) L (𝓝 0) := by
  apply recover b hu
  intro j
  rcases h j with hj|hj
  · refine ⟨w,fun i => entry (b j) v (u i),fun i => ?_,hj⟩
    have he : entry v w (u i) = entry w v (u i) := by
      simp only [entry,toLp_lineDerivOp_lineDerivOp_eq_neg_rieszTransform]
      rw [commute v w]
    rw [he,switch]
  · exact ⟨v,fun i => entry (b j) w (u i),fun i => switch _ _ _ _,hj⟩

end Dar.MixedDerivative
