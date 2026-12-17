module

public import Dar.TestShell
public import Dar.TestCoordinates
public import Dar.CurvatureHull
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

@[expose] public section

/-!
# Uniform approximation of a family of exterior fields on shells
-/

open Set Metric MeasureTheory Module exteriorPower
open scoped ContDiff

namespace Dar.Gibbs
open Competitor Boundary

theorem test_approx {n k : ℕ} {I : Type} [MetricSpace I] [CompactSpace I]
    (W : Set (I × E n)) (ho : IsOpen W)
    (ρ : I → E n → ℝ) (hr : Continuous (Function.uncurry ρ))
    (hnull : ∀ i, ∀ᵐ y ∂volume, ρ i y ≠ 1 ∧ ρ i y ≠ 2)
    (ξ : I → E n → Blade n k)
    (hc : ContinuousOn (Function.uncurry ξ) {p | ρ p.1 p.2 ∈ Icc (1:ℝ) 2})
    (hs : ∀ i y, ρ i y ∈ Icc (1:ℝ) 2 → ξ i y ≠ 0 → (i,y) ∈ W)
    (R : ℝ) (hb : ∀ i y, ρ i y ∈ Icc (1:ℝ) 2 → ‖y‖ ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ i, ∃ f : powersetCard (Fin n) k → E n → ℝ,
      (∀ j, ContDiff ℝ ∞ (f j) ∧ tsupport (f j) ⊆ {y | (i,y) ∈ W} ∧
        ∀ y, ‖fderiv ℝ (f j) y‖ ≤ M) ∧
      Integrable (fun y => ‖{y | ρ i y ∈ Icc (1:ℝ) 2}.indicator (ξ i) y -
        ∑ j, f j y • ιMulti_family ℝ k (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j‖^2) ∧
      (∫ y, ‖{y | ρ i y ∈ Icc (1:ℝ) 2}.indicator (ξ i) y -
        ∑ j, f j y • ιMulti_family ℝ k (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j‖^2) ≤ ε := by
  obtain ⟨M,hM,hm⟩ := Test.shell_uniform W ho ρ hr hnull ξ hc hs R hb hε
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.exteriorPower k
  obtain ⟨N,hN,hc'⟩ := Test.coordinates (n:=n) b hM
  refine ⟨N,hN,?_⟩
  intro i
  obtain ⟨g,hg,hg',h₁,h₂,h₃⟩ := hm i
  obtain ⟨f,hf,he⟩ := hc' g hg h₁
  refine ⟨f,fun j => ⟨(hf j).1,(hf j).2.1.trans hg',(hf j).2.2⟩,?_⟩
  have he' (y : E n) : ∑ j, f j y • ιMulti_family ℝ k
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j = g y := by
    simpa only [b,exteriorPower.basis_apply] using he y
  simp only [he']
  exact ⟨h₂,h₃.le⟩

end Dar.Gibbs
