module

public import Dar.GibbsSlice
public import Dar.RayAction
public import Dar.GibbsRange

@[expose] public section

/-!
# Radial and tangential components of a pulled-back blade

At a fixed radius, the shear projects a test vector onto the level
surface of the gradient norm along the radial direction. This choice
simultaneously cancels the radial part of the Hessian and the extra
terms in the exterior product with the radial differential.
-/

open Set MeasureTheory Filter Module TauCeti exteriorPower ConvexBody Metric Topology
open scoped RealInnerProductSpace Pointwise

namespace Dar.Gibbs
open Competitor Boundary Boundary.Smoothing

noncomputable section

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {s t h : ℝ}
  {x : E n} {α : E n → Form n k} {g : E n → ℝ}

/-- Tangent map for a test vector on a fixed level of the gradient norm. -/
def shear (K : ConvexBody (E n)) (x : E n) (t : ℝ) : E n →L[ℝ] E n :=
  let u := normal K x
  let a := ⟪u.val,x⟫
  let d := fderiv ℝ (fun y => ‖gradient (potential K) y‖) (ψ K x t)
  (t*a) • (angular u - (a • d.comp (angular u)).smulRight x)

theorem shear_apply (K : ConvexBody (E n)) (x : E n) (t : ℝ) (v : E n) :
    let u := normal K x
    let a := ⟪u.val,x⟫
    let d := fderiv ℝ (fun y => ‖gradient (potential K) y‖) (ψ K x t)
    shear K x t v = (t*a) • (angular u v - (a*d (angular u v)) • x) := rfl

private theorem scalar_identity {a : ℝ} (ha : 0 < a) (ht : 0 < t) (n k : ℕ)
    (hn : 1 ≤ n) (b : ℝ) :
    a^(n+1)*t^(n-1) * ((t*a)^k / (t*a)^n / a * (t*a * (a⁻¹*b))) = (t*a)^k*b := by
  rw [mul_pow t a n,pow_succ]
  have hh : t^n = t^(n-1)*t := by rw [← pow_succ,Nat.sub_add_cancel hn]
  rw [hh]
  field_simp

variable (hi : (0:E n) ∈ interior (K : Set (E n))) (hs : 0 < s)
  (he : K = Y+s • unitBall n) (hx : x ∈ frontier (K : Set (E n)))
  (hd : DifferentiableAt ℝ (gauss Y) x) (ht : 0 < t)

include hi hs he hx hd ht

theorem hessian_shear (v : E n) :
    fderiv ℝ (gradient (potential K)) (ψ K x t) (shear K x t v) = t • shape Y x v :=
  ((shell_shear hi hs he hx hd ht).2 v).2

omit hd in
theorem radial_shear (v : E n) :
    fderiv ℝ (Boundary.radial K) (ψ K x t) (shear K x t v) = angular (normal K x) v := by
  have ha := normal_inner_pos hi hx
  rw [ψ,(ray_derivative hi hs he hx (mul_pos ht ha)).2]
  let u := normal K x
  let a := ⟪u.val,x⟫
  let d := fderiv ℝ (fun y => ‖gradient (potential K) y‖) (ψ K x t)
  let b := a * d (angular u v)
  have hh : ⟪u.val,shear K x t v⟫ / a = -((t*a)*b) := by
    change ⟪u.val,(t*a) • (angular u v - b • x)⟫ / a = _
    rw [real_inner_smul_right,inner_sub_right,angular_orthogonal,real_inner_smul_right]
    change t*a * (0 - b*a) / a = _
    have ha' : 0 < a := ha
    field_simp
    ring
  change (t*a)⁻¹ • (shear K x t v - (⟪u.val,shear K x t v⟫ / a) • x) = angular u v
  rw [hh,neg_smul,sub_neg_eq_add]
  change (t*a)⁻¹ • ((t*a) • (angular u v - b • x) + (t*a*b) • x) = _
  rw [smul_sub,smul_smul,sub_add_cancel,inv_smul_smul₀ (mul_pos ht ha).ne']

private theorem inserted (v : Blade n k) (ξ : Blade n k) :
    let u := normal K x
    let a := ⟪u.val,x⟫
    let d := fderiv ℝ (fun y => ‖gradient (potential K) y‖) (ψ K x t)
    (t*a)^k * (a * ⟪insertOne d v,prepend n k x (exteriorPower.map k (angular u).toLinearMap ξ)⟫) =
      ⟪v,exteriorPower.map k (shear K x t).toLinearMap ξ⟫ := by
  intro u a d
  have ha : 0 < a := normal_inner_pos hi hx
  obtain ⟨hdx,hdv⟩ := shell_shear hi hs he hx hd ht
  have hv : ξ ∈ Submodule.span ℝ (range (ιMulti ℝ k (M := E n))) := by simp [ιMulti_span]
  induction hv using Submodule.span_induction with
  | zero => simp
  | add b c _ _ hb hc => simp only [map_add,inner_add_right,mul_add,hb,hc]
  | smul r b _ hb =>
    simp only [map_smul]
    erw [real_inner_smul_right,real_inner_smul_right,← hb]
    ring
  | mem b hb =>
    obtain ⟨w,rfl⟩ := hb
    let e := angular u ∘ w
    let f := fun i => a*d (e i)
    let l := fun i => e i - f i • x
    have hq : (shear K x t).toLinearMap ∘ w = (fun i => (t*a) • l i) := rfl
    have hl : ∀ i, d (e i - f i • x) = 0 := fun i => (hdv (w i)).1
    rw [map_apply_ιMulti,map_apply_ιMulti,hq,
      AlternatingMap.map_smul_univ _ (fun _ => t*a) l]
    change (t*a)^k * (a * ⟪insertOne d v,prepend n k x (ιMulti ℝ k e)⟫) = _
    rw [insertOne_shear d v x e f hl,real_inner_smul_right,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    have hdx' : d x = a⁻¹ := hdx
    rw [hdx',mul_inv_cancel_left₀ ha.ne']

theorem shell_at_ψ (ξ : U n → Blade n k) (B : E n → Blade n k) :
    let u := normal K x
    let a := ⟪u.val,x⟫
    a^(n+1)*t^(n-1)*shellPair K ξ B (ψ K x t) =
      ⟪B (ψ K x t), exteriorPower.map k (shear K x t).toLinearMap (ξ u)⟫ := by
  intro u a
  have ha : 0 < a := normal_inner_pos hi hx
  have hr : gauge (K : Set (E n)) (ψ K x t) = t*a := gauge_ray hi hx (mul_pos ht ha)
  have hu : normal K (Boundary.radial K (ψ K x t)) = u := by
    rw [ψ,radial_smul _ _ (mul_pos ht ha),radial_fixed hi hx]
  have hh : Competitor.h K u = a := by
    rw [show a = ⟪u.val,x⟫ from rfl,real_inner_comm]
    exact (mem_bundle_iff.mpr (normal_spec ⟨0,hi⟩ hx)).2.symm
  let d := fderiv ℝ (fun y => ‖gradient (potential K) y‖) (ψ K x t)
  let V := B (ψ K x t)
  let b := ⟪insertOne d V,prepend n k x (exteriorPower.map k (angular u).toLinearMap (ξ u))⟫
  rw [← inserted hi hs he hx hd ht,shellPair,shellTest]
  simp only [hr,hu,hh]
  have hp : prepend n k (ψ K x t) = (t*a) • prepend n k x := map_smul _ _ _
  erw [hp,_root_.smul_apply,real_inner_smul_right,real_inner_smul_right]
  change a^(n+1)*t^(n-1)*((t*a)^k/(t*a)^n/a*(t*a*b)) = (t*a)^k*(a*b)
  simpa only [inv_mul_cancel_left₀ ha.ne'] using scalar_identity ha ht n k (NeZero.pos n) (a*b)

end
end Dar.Gibbs
