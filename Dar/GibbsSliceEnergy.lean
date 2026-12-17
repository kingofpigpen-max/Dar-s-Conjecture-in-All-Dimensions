module

public import Dar.GibbsProjectionLift
public import Dar.GibbsSlice
public import Dar.GibbsRange

@[expose] public section

/-!
# The curvature energy at fixed radius

The shape operator supplies a Gram factorization. Lift the remaining
angular projection through the square root of the Hessian.
-/

open Set Metric MeasureTheory Filter Module TauCeti exteriorPower ConvexBody
open scoped RealInnerProductSpace Pointwise NNReal ContDiff

namespace Dar.Gibbs
open Competitor Boundary

noncomputable section

variable {n k : ℕ}

variable [NeZero n] {K Y : ConvexBody (E n)} {s t h : ℝ} {x : E n}
  {α : E n → Form n k} {g : E n → ℝ}

omit [NeZero n] in
private theorem tangent_frame (u : U n) {S : E n →L[ℝ] E n} (hp : S.IsPositive)
    {D : E n →L[ℝ] E n} {a : ℝ} (he : ∀ v, a • angular u (S (angular u v)) = D v)
    (v : Blade n k) :
    ⟪exteriorPower.map k D.toLinearMap v,v⟫ =
      a^k * ∑ i : powersetCard (Fin n) k,
        ⟪v,ιMulti ℝ k (angular u ∘ root S ∘ tuple i)⟫^2 := by
  let T := ((root S).comp (angular u)).toLinearMap
  let Q := ((angular u).comp (root S)).toLinearMap
  have hπ (x y : E n) : ⟪angular u x,y⟫ = ⟪x,angular u y⟫ :=
    (congrArg (fun D : E n →L[ℝ] E n => ⟪D x,y⟫) (angular_adjoint u).symm).trans
      (ContinuousLinearMap.adjoint_inner_left _ _ _)
  have ht (x y : E n) : ⟪T x,y⟫ = ⟪x,Q y⟫ :=
    ((root_pos hp).isSymmetric (angular u x) y).trans (hπ _ _)
  have hd (x y : E n) : ⟪D x,y⟫ = ⟪a • T x,T y⟫ := by
    rw [← he,real_inner_smul_left,real_inner_smul_left,hπ]
    have hw : S (angular u x) = root S (root S (angular u x)) :=
      (DFunLike.congr_fun (root_sq hp) (angular u x)).symm
    rw [hw]
    exact congrArg (a * ·) ((root_pos hp).isSymmetric (root S (angular u x)) (angular u y))
  exact frame_energy D.toLinearMap T Q a hd ht v

private theorem radius_apply {F : E n → ℝ} (H : Potential F) (hh : 0 < h)
    (ha : Controlled F α g) (u : U n) (ht : t ∈ Icc (1:ℝ) 2)
    {y : E n} (hy : gradient F y = t • u.val) (w : Fin k → E n)
    (D : E n →ₗ[ℝ] E n) (hd : ∀ v, angular u (root (fderiv ℝ (gradient F) y) v) =
      root (fderiv ℝ (gradient F) y) (D v)) :
    ⟪sliceVector F h α u t,ιMulti ℝ k (angular u ∘ root (fderiv ℝ (gradient F) y) ∘ w)⟫ =
      t^k * ∫ z in noiseBall n, ζ n z * endpoint F h α (D ∘ w) y z := by
  rw [H.slice_apply hh ha u ht,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold endpoint flow
  simp only [Function.comp_apply,angular_self,hy]
  simp only [hd]
  rw [mul_left_comm]
  congr 1
  simpa only [Function.comp_def,Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using!
    (α (T F h z (t • u.val))).map_smul_univ (fun _ => t)
      (fun i => fderiv ℝ (T F h z) (t • u.val) (root (fderiv ℝ (gradient F) y) (D (w i))))

def sliceCost (n k : ℕ) (R L : ℝ) :=
  R^k * ∑ _ : powersetCard (Fin n) k, ((2:ℝ)^k)^2 * (noiseBound n ^ 2 * ((1+Real.sqrt L * R)^k)^2)

omit [NeZero n] in
theorem sliceCost_nonneg {R : ℝ} (hr : 0 < R) (L : ℝ) : 0 ≤ sliceCost n k R L := by
  unfold sliceCost
  positivity

theorem slice_energy (hi : (0:E n) ∈ interior (K : Set (E n))) (hs : 0 < s)
    (he : K = Y+s • unitBall n) (hx : x ∈ frontier (K : Set (E n)))
    (hd : DifferentiableAt ℝ (gauss Y) x) (ht : t ∈ Icc (1:ℝ) 2)
    (hh : 0 < h) (ha : Controlled (potential K) α g)
    {R : ℝ} (hR : (K : Set (E n)) ⊆ closedBall 0 R)
    {L : ℝ≥0} (hl : LipschitzWith L (gradient (potential K))) :
    let v := sliceVector (potential K) h α (normal K x) t
    ⟪curvature Y k x v,v⟫ ≤
      sliceCost n k R L * allowance (potential K) h g k (ψ K x t) := by
  intro v
  let H := Smoothing.gauge_potential hi hs he
  let y := ψ K x t
  let u := normal K x
  let a := ⟪u.val,x⟫
  let S := fderiv ℝ (gradient (potential K)) y
  have hs' : S.IsPositive := positive_hessian H.convex H.diff y
  have ht' := zero_lt_one.trans_le ht.1
  have hp : 0 < a := normal_inner_pos hi hx
  have h₀ : a ≤ ‖x‖ := by
    simpa only [norm_eq_of_mem_sphere,one_mul] using real_inner_le_norm u.val x
  have hu : a ≤ R := h₀.trans
    (mem_closedBall_zero_iff.mp (hR (K.isClosed.frontier_subset hx)))
  have hq := H.allowance_nonneg hh k ha.nonneg y
  have h₁ : ⟪curvature Y k x v,v⟫ =
      a^k * ∑ i : powersetCard (Fin n) k,
        ⟪v,ιMulti ℝ k (angular u ∘ root S ∘ tuple i)⟫^2 :=
    tangent_frame u hs' (D := shape Y x) (shell_metric hi hs he hx hd ht') v
  have hxS : S x = a⁻¹ • u.val :=
    (potential_hessian_ray hi hs he hx hd (mul_pos ht' hp)).2.1
  obtain ⟨D,hD,hD'⟩ := lift_projection (k:=k) hs' (norm_fderiv_le_of_lipschitz ℝ hl) u x hp hu hxS
  rw [h₁,sliceCost,mul_assoc,Finset.sum_mul]
  refine mul_le_mul (pow_le_pow_left₀ hp.le hu k) (Finset.sum_le_sum ?_)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (pow_nonneg (hp.le.trans hu) k)
  intro i _
  have h₂ := H.endpoint_average hh (noiseBound_spec n) ha.nonneg ha.integrable
    (H.ae_flow hh y ha.energy) (D ∘ tuple i)
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (hD' i) (mul_nonneg (sq_nonneg _) hq))
  rw [mul_right_comm (noiseBound n ^ 2)] at h₃
  rw [show ⟪v,ιMulti ℝ k (angular u ∘ root S ∘ tuple i)⟫ = _ from
    radius_apply H hh ha u ht (gradient_at_ψ hi hs he hx ht') (tuple i) D hD,mul_pow,mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (pow_nonneg ht'.le _) (pow_le_pow_left₀ ht'.le ht.2 k) _)
    h₃ (sq_nonneg _) (sq_nonneg _)

end
end Dar.Gibbs
