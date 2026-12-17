module

public import Dar.GibbsInsert
public import Dar.AnnulusFormula
public import Dar.GaugeHessian

@[expose] public section

/-!
# Tangent projection and the radial covector

On the ray with gradient t u, differentiate its norm to extract the
radial variable. The remaining derivative is the shape operator after
projection of the input onto the tangent plane.
-/

open Set MeasureTheory Filter Module TauCeti exteriorPower ConvexBody NormedSpace
open scoped RealInnerProductSpace Pointwise

namespace Dar.Gibbs
open Competitor Boundary

noncomputable section

variable {n k : ℕ} {u : U n} {x y : E n} {t s : ℝ}

def angular (u : U n) : E n →L[ℝ] E n := fderiv ℝ NormedSpace.normalize u.val

theorem angular_continuous (n : ℕ) : Continuous (angular (n:=n)) :=
  continuous_iff_continuousAt.mpr fun u =>
    ((smooth_normalize u).continuousAt_fderiv (by simp)).comp continuous_subtype_val.continuousAt

theorem norm_derivative {P : E n → E n} (hd : DifferentiableAt ℝ P y)
    (ht : 0 < t) (he : P y = t • u.val) (v : E n) :
    fderiv ℝ (fun x => ‖P x‖) y v = ⟪u.val,fderiv ℝ P y v⟫ := by
  have hp : P y ≠ 0 := he.symm ▸ smul_ne_zero ht.ne' (ne_zero_of_mem_unit_sphere u)
  have hn := (hd.norm ℝ hp).hasFDerivAt
  have hd' := hd.hasFDerivAt.norm_sq
  simp only [sq] at hd'
  have h := DFunLike.congr_fun ((hn.fun_mul hn).unique hd') v
  simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    innerSL_apply_apply,he,norm_smul_of_nonneg ht.le,norm_eq_of_mem_sphere,mul_one,
    real_inner_smul_left,two_smul] at h
  apply mul_left_cancel₀ ht.ne'
  linarith

theorem angular_apply (u : U n) (v : E n) :
    angular u v = v - ⟪u.val,v⟫ • u.val := by
  have hu := ne_zero_of_mem_unit_sphere u
  have h := (differentiableAt_id.norm ℝ hu).hasFDerivAt.fun_smul
    ((smooth_normalize u).differentiableAt (by simp)).hasFDerivAt
  have hg : (fun x : E n => ‖id x‖ • normalize x) = id := funext norm_smul_normalize
  rw [hg] at h
  have he := DFunLike.congr_fun (h.unique (hasFDerivAt_id _)) v
  have hn := norm_derivative (y := u.val) (u:=u) differentiableAt_id zero_lt_one
    (one_smul ℝ u.val).symm v
  rw [_root_.add_apply,_root_.smul_apply,ContinuousLinearMap.smulRight_apply,
    hn,normalize_at_unit,fderiv_id] at he
  simp only [id_eq,norm_eq_of_mem_sphere,one_smul,ContinuousLinearMap.id_apply] at he
  exact eq_sub_iff_add_eq.mpr he

theorem angular_orthogonal (u : U n) (v : E n) : ⟪u.val,angular u v⟫ = 0 := by
  rw [angular_apply,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere,one_pow,mul_one,sub_self]

theorem angular_self (u : U n) (v : E n) : angular u (angular u v) = angular u v := by
  rw [angular_apply u (angular u v),angular_orthogonal,zero_smul,sub_zero]

theorem angular_adjoint (u : U n) : (angular u).adjoint = angular u := by
  ext x : 1
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,angular_apply,angular_apply,inner_sub_left,
    inner_sub_right,real_inner_smul_left,real_inner_smul_right,real_inner_comm x u.val,mul_comm]

variable [NeZero n] {K Y : ConvexBody (E n)}

def shellTest (K : ConvexBody (E n)) (ξ : U n → Blade n k) (y : E n) : Blade n (k+1) :=
  let u := normal K (Boundary.radial K y)
  let r := gauge (K : Set (E n)) y
  (r^k / r^n / Competitor.h K u) • prepend n k y (exteriorPower.map k (angular u).toLinearMap (ξ u))

def shellPair (K : ConvexBody (E n)) (ξ : U n → Blade n k) (B : E n → Blade n k) (y : E n) :=
  ⟪insertOne (fderiv ℝ (fun y => ‖gradient (potential K) y‖) y) (B y),shellTest K ξ y⟫

variable (hi : (0:E n) ∈ interior (K : Set (E n))) (hs : 0 < s)
  (he : K = Y+s • unitBall n) (hx : x ∈ frontier (K : Set (E n)))
  (hd : DifferentiableAt ℝ (gauss Y) x) (ht : 0 < t)
include hi hs he hx

theorem gradient_at_ψ (ht : 0 < t) :
    gradient (potential K) (ψ K x t) = t • (normal K x).val := by
  have ha := normal_inner_pos hi hx
  rw [ψ,gradient_ray hi hs he hx (mul_pos ht ha),mul_div_cancel_right₀ _ ha.ne']

include hd

theorem shape_on_tangent :
    (shape Y x).IsPositive ∧ shape Y x (normal K x).val = 0 ∧
    ∀ v, angular (normal K x) (shape Y x v) = shape Y x v := by
  have hb : (normal K x,x) ∈ bundle (Y+s • unitBall n) := by
    rw [← he]
    exact mem_bundle_iff.mpr (normal_spec ⟨0,hi⟩ hx)
  have h₀ : 0 < coreDist Y x := by rw [coreDist_eq hs.le hb]; exact hs
  have hw := shape_positive h₀ hd
  have hz := shape_normal h₀ hd
  rw [frontier_gauss hi hs he hx] at hz
  refine ⟨hw,hz,fun v => ?_⟩
  have h₁ : ⟪shape Y x (normal K x).val,v⟫ = ⟪(normal K x).val,shape Y x v⟫ :=
    hw.isSymmetric _ _
  rw [angular_apply,← h₁,hz,inner_zero_left,zero_smul,sub_zero]

include ht

theorem shell_metric :
    let u := normal K x
    let a := ⟪u.val,x⟫
    let S := fderiv ℝ (gradient (potential K)) (ψ K x t)
    ∀ v, a • angular u (S (angular u v)) = shape Y x v := by
  intro u a S v
  obtain ⟨_,hz,hw⟩ := shape_on_tangent hi hs he hx hd
  have ha := normal_inner_pos hi hx
  have h₁ := (potential_hessian_ray hi hs he hx hd (mul_pos ht ha)).2.2 0 0
  apply ext_inner_right ℝ
  intro w
  have hsym (v w : E n) : ⟪angular u v,w⟫ = ⟪v,angular u w⟫ := by
    exact (congrArg (fun D : E n →L[ℝ] E n => ⟪D v,w⟫) (angular_adjoint u).symm).trans
      (ContinuousLinearMap.adjoint_inner_left _ _ _)
  have h₂ : ⟪S (angular u v),angular u w⟫ = ⟪shape Y x v,angular u w⟫ / a := by
    have hq := h₁ (angular u v) (angular u w) (angular_orthogonal _ _) (angular_orthogonal _ _)
    simp only [zero_smul,zero_add,zero_mul] at hq
    refine hq.trans ?_
    rw [angular_apply u v,map_sub,map_smul,hz,smul_zero,sub_zero]
  rw [real_inner_smul_left,hsym,h₂,← hsym,hw,mul_div_cancel₀ _ ha.ne']

theorem shell_shear :
    let u := normal K x
    let a := ⟪u.val,x⟫
    let S := fderiv ℝ (gradient (potential K)) (ψ K x t)
    let d := fderiv ℝ (fun y => ‖gradient (potential K) y‖) (ψ K x t)
    d x = a⁻¹ ∧ ∀ v, d (angular u v - (a*d (angular u v)) • x) = 0 ∧
      S ((t*a) • (angular u v - (a*d (angular u v)) • x)) = t • shape Y x v := by
  intro u a S d
  have ha : 0 < a := normal_inner_pos hi hx
  obtain ⟨hp,hx',_⟩ := potential_hessian_ray hi hs he hx hd (mul_pos ht ha)
  have hxS : S x = a⁻¹ • u.val := hx'
  have hd' (v) : d v = ⟪u.val,S v⟫ :=
    norm_derivative hp ht (gradient_at_ψ hi hs he hx ht) v
  have hdx : d x = a⁻¹ := by
    rw [hd',hxS,real_inner_smul_right,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,
      one_pow,mul_one]
  refine ⟨hdx,fun v => ⟨?_,?_⟩⟩
  · rw [map_sub,map_smul,hdx,smul_eq_mul]
    field_simp
    ring
  · have hq : a • angular u (S (angular u v)) = shape Y x v := shell_metric hi hs he hx hd ht v
    rw [← hq,angular_apply u (S _),←hd',map_smul,map_sub,map_smul,hxS,smul_smul,
      mul_comm a (d _),mul_inv_cancel_right₀ ha.ne',smul_smul]

end
end Dar.Gibbs
