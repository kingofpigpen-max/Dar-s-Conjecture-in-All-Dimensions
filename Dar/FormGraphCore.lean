module

public import Dar.FormTraceExtension

@[expose] public section

/-!
# The smooth core of the spherical graph

The lower component of a test pair is unrestricted. Its derivative
is an exact variation on the normal domain. The upper component must
satisfy the absolute boundary condition. Applying this to the trace
and exterior derivative of a smooth form gives the required graph
element whenever the form and its derivative are both absolute.
-/

open Module Metric Filter TauCeti Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

open Vanishing

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  {A : Opens (RadialSphere W)} {H Z : W → ℝ} {t p : ℝ}
  (hH : Support H) (hZ : Support Z) (hs : SmoothAway H) (hz : SmoothAway Z)
  (ht : 0 < t) (hA : ∀ u, 0 < onSphere (Z-H) u → u ∈ A)
  (hp : p ∈ Icc (0 : ℝ) 1)

include hs hz hp in
theorem smooth_test
    (β : SmoothForm (𝓡 (n+1)) (RadialSphere W) ℝ k)
    (γ : SmoothForm (𝓡 (n+1)) (RadialSphere W) ℝ (k+2))
    (hg : Absolute o H Z p t γ.val) :
    ∃ z : tests o H Z p t (exactCutoffs (n := n) k hH hZ ht hA),
      z.val.1 = (asField β,asField γ) := by
  obtain ⟨d,hd,hd'⟩ := exact_variation o hH hZ ht hA β
  obtain ⟨c,hc⟩ := trace_extension o (hH.difference hZ) (hH.segment hZ hp)
    (hs.difference hz) (hs.segment hz p) ht γ
  exact ⟨⟨((asField β,asField γ),(d,asField c)),hg,hd,hd',hc⟩,rfl⟩

set_option maxHeartbeats 1000000 in
include hs hz hp in
theorem smooth_domain (α : SmoothForm (𝓡 (n+1)) (RadialSphere W) ℝ (k+1))
    (ha : Absolute o H Z p t α.val)
    (hd : Absolute o H Z p t (mextDerivₗ (𝓡 (n+1)) (k+1) α).val) :
    let S := exactCutoffs (n := n) k hH hZ ht hA
    ∃ z : tests o H Z p t S, (asField α,z) ∈ domain o S H Z p t := by
  intro S
  obtain ⟨β,hβ⟩ := trace_extension (k := k) o (hH.difference hZ) (hH.segment hZ hp)
    (hs.difference hz) (hs.segment hz p) ht α
  obtain ⟨z,he⟩ := smooth_test o hH hZ hs hz ht hA hp β (mextDerivₗ (𝓡 (n+1)) (k+1) α) hd
  have h₀ : z.val.1.1 = asField β := congrArg Prod.fst he
  have h₁ : z.val.1.2 = asField (mextDerivₗ (𝓡 (n+1)) (k+1) α) := congrArg Prod.snd he
  refine ⟨z,ha,?_,?_⟩
  · change HasTrace o (Z-H) (H + p • (Z-H)) t (asField α) z.val.1.1
    rw [h₀]
    exact hβ
  · change HasD o (Z-H) t (asField α) z.val.1.2
    rw [h₁]
    exact fun u _ => dMap_smooth o α u



end

end Dar.Forms.Projective.Pole
