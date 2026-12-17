module

public import Dar.RayTransfer
public import Dar.RollingRay
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

@[expose] public section

/-!
# Ambient differentiability off the core

The residual of the metric projection is Lipschitz. Away from the
core, normalization preserves its points of differentiability.
-/

open MeasureTheory Metric Set Convex ConvexBody Filter Topology
open scoped Pointwise NNReal ENNReal RealInnerProductSpace

namespace Dar.Boundary
open Competitor

variable {n : ℕ} {Y : ConvexBody (E n)} {s : ℝ}


theorem gauss_ae_volume (Y : ConvexBody (E n)) :
    ∀ᵐ x ∂volume, x ∉ Y → DifferentiableAt ℝ (gauss Y) x := by
  filter_upwards [(residual_lipschitz Y).ae_differentiableAt (μ := volume)] with x hx
  intro h
  have he : x - nearest Y x ≠ 0 := fun he =>
    h ((sub_eq_zero.mp he).symm ▸ nearest_mem Y x)
  exact ((hx.norm ℝ he).inv (norm_ne_zero_iff.mpr he)).smul hx

/-- The ambient shape operator exists at almost every point of any
positive parallel surface, including a prescribed surface. -/
theorem gauss_ae_surf [NeZero n] (hn : 2 ≤ n) (hs : 0 < s)
    (hi : (interior ((Y + s • unitBall n) : Set (E n))).Nonempty) :
    ∀ᵐ x ∂surf (Y + s • unitBall n), DifferentiableAt ℝ (gauss Y) x :=
  ray_transfer hn hs hi (measurableSet_of_differentiableAt ℝ (gauss Y))
    (gauss_ae_volume Y) (fun _ _ hy _ ht => (differentiable_gauss_ray hy ht hs).mp)

end Dar.Boundary
