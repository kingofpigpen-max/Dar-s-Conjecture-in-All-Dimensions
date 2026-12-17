module

public import Dar.EllipsoidOrder
public import Dar.MixedSlot

@[expose] public section

/-!
# Degeneration to a disk

Adding a small multiple of the identity to an orthogonal projection
gives an injective map. The ellipsoid converges to the unit disk in
the subspace, with a Hausdorff bound independent of the subspace.
-/

open MeasureTheory Metric Set ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace Dar.Boundary.Ellipsoid
open Competitor ContinuousLinearMap

variable {n : ℕ} {T : E n →L[ℝ] E n} {u : U n} {x y : E n}


variable [NeZero n] {K L A B Z : ConvexBody (E n)} {s t d a b : ℝ}

variable (V : Submodule ℝ (E n))

noncomputable def flatten (t : ℝ) : E n →L[ℝ] E n :=
  V.starProjection + t • ContinuousLinearMap.id ℝ (E n)

omit [NeZero n] in
theorem flatten_injective (ht : 0 < t) : Function.Injective (flatten V t) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h := V.starProjection_inner_eq_zero x _ (V.starProjection_apply_mem x)
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at h
  have hp := congrArg (fun y => ⟪x,y⟫) hx
  change ⟪x,V.starProjection x + t • x⟫ = ⟪x,(0 : E n)⟫ at hp
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,inner_zero_right] at hp
  by_contra he
  have := mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr he))
  linarith only [h,hp,this,sq_nonneg ‖V.starProjection x‖]

omit [NeZero n] in
theorem disk : body V.starProjection = (unitBall n).map V.starProjection := by
  rw [body,(isSelfAdjoint_starProjection V).adjoint_eq]

omit [NeZero n] in
theorem flatten_limit :
    Tendsto (fun t => body (flatten V t)) (𝓝[>] (0 : ℝ)) (𝓝 (body V.starProjection)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)] with t ht he
  have ht' : 0 < t := ht
  have hd (x : E n) (hx : ‖x‖ ≤ 1) :
      dist (adjoint (flatten V t) x) (adjoint V.starProjection x) ≤ t := by
    rw [flatten,map_add,map_smulₛₗ,conj_trivial,adjoint_id,add_apply,smul_apply,id_apply,
      dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht'.le]
    exact mul_le_of_le_one_right ht'.le hx
  apply lt_of_le_of_lt _ (show t < ε from he)
  apply hausdorffDist_le_of_mem_dist ht'.le
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_body.mp hy
    exact ⟨_,mem_body.mpr ⟨x,hx,rfl⟩,hd x hx⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_body.mp hy
    exact ⟨_,mem_body.mpr ⟨x,hx,rfl⟩,(dist_comm _ _).trans_le (hd x hx)⟩

omit [NeZero n] in
theorem TestOrder.disk_test (h : TestOrder a Z K) {f : U n → ℝ} (hf : Continuous f)
    (hp : ∀ u, 0 ≤ f u) :
    a * mixed Z (body V.starProjection) f ⟨n-2,by omega⟩ ≤
      mixed K (body V.starProjection) f ⟨n-2,by omega⟩ := by
  let k : Fin (n+1) := ⟨n-2,by omega⟩
  have hc (Y : ConvexBody (E n)) :=
    ((continuous_mixed hf k).tendsto (Y,body V.starProjection)).comp
      (tendsto_const_nhds.prodMk_nhds (flatten_limit V))
  apply le_of_tendsto_of_tendsto ((hc Z).const_mul a) (hc K)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h _ (flatten_injective V ht) f hf hp

open Convex

theorem TestOrder.linear_test {j : ℕ} {K Z : ConvexBody (E (j+1))}
    (h : TestOrder a Z K) (V : Submodule ℝ (E (j+1))) (q : Fin j)
    {f : U (j+1) → ℝ} (hf : Continuous f) (hp : ∀ u, 0 ≤ f u) :
    a * (∫ u, f u ∂mixedSurfaceAreaMeasure
      (Function.update (fun _ => body V.starProjection) q Z)) ≤
      ∫ u, f u ∂mixedSurfaceAreaMeasure (Function.update (fun _ => body V.starProjection) q K) := by
  have hj : 0 < (j : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt q.isLt
  have he := h.disk_test V hf hp
  have ei : (⟨j+1-2,by omega⟩ : Fin (j+1+1)) = ⟨j-1,by omega⟩ := Fin.ext (by dsimp; omega)
  rw [ei] at he
  rw [mixed_next Z _ hf q,mixed_next K _ hf q,mul_left_comm] at he
  exact (mul_le_mul_iff_right₀ hj).mp he

end Dar.Boundary.Ellipsoid
