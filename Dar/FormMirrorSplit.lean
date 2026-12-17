module

public import Dar.FormMirrorTrace

@[expose] public section

/-!
# Splitting the local trace integral

The lower-order term is the metric trace of a frozen input.
The leading term is precisely the one paired with the exterior
derivative in the half-space estimate.
-/

open Module Metric Filter TauCeti Set MeasureTheory TopologicalSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

open Halfspace Vanishing

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] {o : Orientation ℝ W (Fin (n+1+1))}
  {u : sphere (0 : W) 1} {H Z F B : W → ℝ} {t p : ℝ} {e z : Plane n}

namespace Fitted

variable (A : Fitted o u F B t e) (θ : Plane n → ℝ)

abbrev basis (n : ℕ) := LocalChart.coordsBasis n

def matrix (k : ℕ) (x : Plane n) : Form (Plane n) k →L[ℝ] Form (Plane n) k :=
  θ (A.D.toOpenPartialHomeomorph x) • pullCLM (fderiv ℝ A.D.toOpenPartialHomeomorph x) k

def insertField (a : Plane n → Form (Plane n) k) (x : Plane n) : Form (Plane n) k :=
  A.matrix θ k x (a (A.D.toOpenPartialHomeomorph x))

def traceAt (a : Plane n → Form (Plane n) (k+1)) (z : Plane n) :=
  metricTrace (basis n) (F ∘ lift o u) (B ∘ lift o u) (A.insertField θ a) (A.D.symm z)

def pairAt (k : ℕ) (z : Plane n) : Patch.Bilin (Plane n) k k :=
  let x := A.D.symm z
  let M := tensor (F ∘ lift o u) (B ∘ lift o u) x
  |(fderiv ℝ A.D.symm z).det| • ((density (n+1) (F ∘ lift o u) x)⁻¹ •
    ((components (basis n) M).det •
      LinearMap.comp (alternatingFormInner (Plane n) k) (pullCLM M.inverse k).toLinearMap))

omit [FiniteDimensional ℝ W] in
theorem formPair_eq (z : Plane n) (a b : Form (Plane n) k) :
    A.formPair k z a b = A.pairAt k z (pullCLM (A.D.forward z) k a)
      (pullCLM (A.D.forward z) k b) := rfl

private theorem scale_smooth {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {x : V} {f : V → ℝ} {g : V → G}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => f y • g y) x := hf.smul hg

omit [FiniteDimensional ℝ W] in
theorem matrix_smooth {x : Plane n} (hx : x ∈ A.D.source)
    (hθ : ContDiffAt ℝ ∞ θ (A.D.toOpenPartialHomeomorph x)) (k : ℕ) :
    ContDiffAt ℝ ∞ (A.matrix θ k) x := by
  have h := A.D.smooth _ hx
  exact scale_smooth (hθ.comp x h)
    ((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
      (𝕜 := ℝ) (E := Plane n) (F := Plane n) (G := ℝ) (ι := Fin k) ∞).contDiffAt.comp x
        (h.fderiv_right (m := ∞) (by simp)))

omit [FiniteDimensional ℝ W] in
theorem traceAt_split (hz : z ∈ A.D.target) (hθ : ContDiffAt ℝ ∞ θ z)
    {a : Plane n → Form (Plane n) (k+1)} (ha : DifferentiableAt ℝ a z) :
    A.traceAt θ a z = A.traceAt θ (fun _ => a z) z +
      ∑ i, (θ z • pullCLM (A.D.forward z) (k+1) (fderiv ℝ a z (basis n i))).curryLeft
        (adjoint (tensor (F ∘ lift o u) (B ∘ lift o u) (A.D.symm z)).inverse
          (adjoint (A.D.forward z) (basis n i))) := by
  have hx := A.D.map_target hz
  have he : A.D.toOpenPartialHomeomorph (A.D.symm z) = z := A.D.right_inv hz
  have hm := A.matrix_smooth θ hx (by rw [he]; exact hθ) (k+1)
  have h := trace_freeze (basis n) (F ∘ lift o u) (B ∘ lift o u)
    (hm.differentiableAt (by simp)) ((A.D.smooth _ hx).differentiableAt (by simp))
    (a := a) (by rw [he]; exact ha)
  simp only [he,matrix,_root_.smul_apply] at h
  exact h

end Fitted

end

end Dar.Forms.Projective.Pole
