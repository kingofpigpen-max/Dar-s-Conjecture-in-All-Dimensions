module

public import Dar.RayLift
public import Dar.GibbsFactor
public import Dar.WedgeNorm
public import Dar.CurvatureIntegrable

@[expose] public section

/-!
# The metric inequality for radial projection

The squared radial term in the Hessian is discarded before applying
monotonicity of the exterior power. This works even when the second
fundamental form has a kernel.
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Metric exteriorPower
open scoped RealInnerProductSpace Pointwise NNReal Manifold Topology

namespace Dar.Boundary.Smoothing
open Competitor Vanishing

noncomputable section

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {x : E n}
  {r s t : ℝ} {Γ v : E n → E n} {M : ℝ≥0}

open LinearMap

omit [NeZero n] in
theorem projected_metric {A B T : E n →L[ℝ] E n} {c : ℝ}
    (hA : A.IsPositive) (hB : B.IsPositive) (hc : 0 ≤ c)
    (h : ∀ z, ⟪A (T z),T z⟫ ≤ c * ⟪B z,z⟫) (w : Fin k → E n) :
    ⟪exteriorPower.map k A.toLinearMap (ιMulti ℝ k (T ∘ w)),ιMulti ℝ k (T ∘ w)⟫ ≤
      c^k * ‖ιMulti ℝ k (Gibbs.root B ∘ w)‖^2 := by
  let L := T.toLinearMap
  let D := A.toLinearMap
  let S := B.toLinearMap
  let P := (Gibbs.root B).toLinearMap
  have hD : (adjoint L ∘ₗ D ∘ₗ L).IsPositive := hA.toLinearMap.adjoint_conj L
  have he (v z : E n) : ⟪(adjoint L ∘ₗ D ∘ₗ L) v,z⟫ = ⟪D (L v),L z⟫ :=
    adjoint_inner_left _ _ _
  have hl (z : E n) : ⟪(adjoint L ∘ₗ D ∘ₗ L) z,z⟫ ≤ ⟪(c • S) z,z⟫ := by
    rw [he,LinearMap.smul_apply,real_inner_smul_left]
    exact h z
  have hS (z : E n) : ⟪S z,z⟫ = ⟪(LinearMap.id (R:=ℝ)) (P z),P z⟫ := by
    rw [LinearMap.id_apply,real_inner_self_eq_norm_sq]
    exact (Gibbs.root_norm hB z).symm
  have hq := Wedge.polarized P LinearMap.id hB.toLinearMap.isSymmetric
    isPositive_id.isSymmetric hS
  have hb := Wedge.mono hD (hB.toLinearMap.smul_of_nonneg hc) hl (ιMulti ℝ k w)
  rw [Wedge.congruence L D he,Wedge.scale_map,LinearMap.smul_apply,real_inner_smul_left,
    Wedge.congruence P LinearMap.id hq,exteriorPower.map_id,LinearMap.id_apply,real_inner_self_eq_norm_sq,
    map_apply_ιMulti L,map_apply_ιMulti P] at hb
  exact hb

variable (hi : (0:E n) ∈ interior (K : Set (E n))) (hs : 0 < s)
  (he : K = Y+s • unitBall n) (hx : x ∈ frontier (K : Set (E n))) (ht : 0 < t)

include hi hs he hx ht in
theorem radial_metric (hd : DifferentiableAt ℝ (gauss Y) x) (z : E n) :
    ⟪shape Y x (fderiv ℝ (Boundary.radial K) (t • x) z),fderiv ℝ (Boundary.radial K) (t • x) z⟫ ≤
      (⟪(normal K x).val,x⟫ / t^2) * ⟪fderiv ℝ (gradient (potential K)) (t • x) z,z⟫ := by
  let u := (normal K x).val
  let a := ⟪u,z⟫ / ⟪u,x⟫
  let b := z - a • x
  have hpos : 0 < ⟪u,x⟫ := normal_inner_pos hi hx
  have hb : ⟪u,b⟫ = 0 := by
    rw [show b = z - a • x from rfl,inner_sub_right,real_inner_smul_right,
      show a = ⟪u,z⟫ / ⟪u,x⟫ from rfl,div_mul_cancel₀ _ hpos.ne',sub_self]
  have H := (potential_hessian_ray hi hs he hx hd ht).2.2 a a b b hb hb
  rw [show a • x+b = z from add_sub_cancel _ _] at H
  rw [(ray_derivative hi hs he hx ht).2,H,map_smul,real_inner_smul_left,real_inner_smul_right]
  change t⁻¹ * (t⁻¹ * ⟪shape Y x b,b⟫) ≤
    ⟪u,x⟫ / t^2 * (a*a + ⟪shape Y x b,b⟫ / ⟪u,x⟫)
  calc
    _ = ⟪u,x⟫ / t^2 * (⟪shape Y x b,b⟫ / ⟪u,x⟫) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (mul_self_nonneg _)) (by positivity)

end
end Dar.Boundary.Smoothing
