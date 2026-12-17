module

public import Dar.RollingTransport
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

/-!
# The radial correction to the surface Jacobian

If a linear map fixes a covector, a correction in the direction of
that covector can be factored out on the left. The determinant formula
then applies even when the original map is singular.
-/

open Set ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace Dar.Boundary
open Competitor

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem det_rank_one_update (l : V →L[ℝ] ℝ) (z : V) :
    LinearMap.det (ContinuousLinearMap.id ℝ V + l.smulRight z).toLinearMap = 1 + l z := by
  classical
  let b := Module.finBasis ℝ V
  let f := fun i => (b.repr z) i
  let g := fun i => l (b i)
  have he : LinearMap.toMatrix b b (l.smulRight z).toLinearMap =
      Matrix.replicateCol Unit f * Matrix.replicateRow Unit g := by
    ext i j
    rw [LinearMap.toMatrix_apply,Matrix.mul_apply]
    change b.repr (l (b j) • z) i = _
    simp [map_smul,f,g,mul_comm]
  change LinearMap.det (LinearMap.id + (l.smulRight z).toLinearMap) = _
  rw [← LinearMap.det_toMatrix b, map_add,LinearMap.toMatrix_id,he,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  have h := congrArg l (b.sum_repr z)
  rw [map_sum] at h
  congr 1
  rw [←h]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]

theorem det_radial_update (l : V →L[ℝ] ℝ) (T : V →L[ℝ] V) (x y : V)
    (hx : l x = 1) (hT : ∀ v, l (T v) = l v) :
    LinearMap.det (T + l.smulRight (y-T x)).toLinearMap =
      l y * LinearMap.det T.toLinearMap := by
  have he : (T + l.smulRight (y-T x)).toLinearMap =
      (ContinuousLinearMap.id ℝ V + l.smulRight (y-T x)).toLinearMap.comp T.toLinearMap := by
    ext v : 1
    change T v + l v • (y-T x) = T v + l (T v) • (y-T x)
    rw [hT]
  rw [he,LinearMap.det_comp,det_rank_one_update,map_sub,hT,hx]
  ring

end Dar.Boundary
