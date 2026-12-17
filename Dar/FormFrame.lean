module

public import Dar.FormFrameMetric
public import Dar.FormStokes

@[expose] public section

/-!
# Pointwise divergence in orthonormal affine coordinates

After a constant linear change of the affine chart one may use the
normalized Hessian at the chosen point as the reference inner product.
The parallel curves and their jets are then determined by the three
fields F, H and α.
-/

open Module
open scoped RealInnerProductSpace

namespace Dar.Forms.Projective

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {k m : ℕ} {x : V} {F H : V → ℝ} {α : V → Form V (k+1)}
  (b : OrthonormalBasis (Fin m) ℝ V)
  (hF : ContDiffAt ℝ 2 F x) (hx : F x ≠ 0) (hH : ContDiffAt ℝ 3 H x)
  (hg : ∀ v w, metric F H x v w = ⟪v,w⟫) (hα : ContDiffAt ℝ 2 α x)

include hF hx hH hg hα in
def frame : FrameData m (α x) where
  basis := b
  first i := covariant (gamma F) α (b i) x
  second j i := second (gamma F) α (b j) (b i) x
  c i := dualHessian F F x (b i)
  symmetric := symmetric_dual b hF
  commutator j i := commutator α hα hF hx (b j) (b i)
  parallel := {
    metric := fun j => metricCurve F H x (b j)
    metricDeriv := fun j => metricRate F H x (b j)
    value := fun j => valueCurve F α x (b j)
    first := fun j i => firstCurve F α x (b j) (b i)
    metric_zero := fun j => metricCurve_zero hg (b j)
    metric_deriv := fun j =>
      metricCurve_derivative (hF.differentiableAt (by simp)) hx hH (b j)
    codazzi := fun j i =>
      metricRate_codazzi (hF.differentiableAt (by simp)) hx hH (b j) (b i)
    value_zero := fun j => value_zero F α x (b j)
    value_deriv := fun j => value_derivative F (hα.differentiableAt (by simp)) (b j)
    first_zero := fun j i => first_zero F α x (b j) (b i)
    first_deriv := fun j i => first_derivative hF hx hα (b j) (b i)
  }

/-- Weighted flux contracted along the frame curves. -/
def fluxCurve (F H : V → ℝ) (α : V → Form V (k+1)) (x : V) (s : ℝ) : ℝ :=
  ∑ j, weightedFlux b (metricCurve F H x (b j) s) (valueCurve F α x (b j) s)
    (fun i => firstCurve F α x (b j) (b i) s) j

include hF hx hH hg hα in
theorem flux_divergence :
    deriv (fluxCurve b F H α x) 0 =
      (∑ i, square (covariant (gamma F) α (b i) x)) -
      (square (extDeriv α x) +
        square (cotrace b fun i => covariant (gamma F) α (b i) x)) +
      (k+1 : ℝ) * variation b (fun j => dualHessian F F x (b j)) (α x) := by
  rw [← differential_eq b α F]
  exact (frame b hF hx hH hg hα).divergence_eq

end

end Dar.Forms.Projective
