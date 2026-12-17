module

public import Dar.EllipsoidTrace

@[expose] public section

/-!
# Realization of tangential forms by radii of ellipsoids

Add a positive multiple of the identity on the tangent plane and
extend by the identity on the normal line. Taking the square root
gives an invertible map whose ellipsoid has the prescribed radius.
This puts the exterior power of the original form in the closed
linear span of the tests.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Dar.Boundary.Ellipsoid
open Competitor ContinuousLinearMap

set_option synthInstance.maxHeartbeats 165000
set_option maxHeartbeats 650000
variable {n k : ℕ} {A : E n →L[ℝ] E n}

private theorem factor_definite (hA : A.IsPositive)
    (hpos : ∀ x, x ≠ 0 → 0 < ⟪A x,x⟫) :
    ∃ T : E n →L[ℝ] E n, Function.Injective T ∧ ∀ x y, ⟪T x,T y⟫ = ⟪A x,y⟫ := by
  let T := (PowerGap.root hA.toLinearMap).toContinuousLinearMap
  have he (x : E n) : ⟪A x,x⟫ = ⟪T x,T x⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact (PowerGap.project_norm hA.toLinearMap x).symm
  refine ⟨T,?_,fun x y => (Wedge.polarized T.toLinearMap LinearMap.id
    hA.isSymmetric LinearMap.IsSymmetric.id he x y).symm⟩
  intro x y hxy
  by_contra h
  have hh := hpos (x-y) (sub_ne_zero.mpr h)
  rw [he,map_sub,hxy,sub_self,inner_zero_right] at hh
  exact lt_irrefl _ hh

theorem radius_approx (u : U n) (hA : A.IsPositive) (hu : A u.val = 0)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    ∃ T : E n →L[ℝ] E n, Function.Injective T ∧ radius T u.val = A + t • unitDeriv u.val := by
  let P := (innerSL ℝ u.val).smulRight u.val
  let D := A + t • unitDeriv u.val + P
  have hn : ‖u.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using u.property
  have hP (x) : P x = ⟪u.val,x⟫ • u.val := rfl
  have hD (x) : ⟪D x,x⟫ = ⟪A x,x⟫ + t*‖x‖^2 + (1-t)*⟪u.val,x⟫^2 := by
    simp only [D,add_apply,smul_apply,hP,unitDeriv_apply,hn,inner_add_left,
      real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq,one_pow,div_one,inv_one]
    ring
  have hp (x) : t*‖x‖^2 ≤ ⟪D x,x⟫ := by
    rw [hD]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (hA.inner_nonneg_left x))
      (mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _))
  have hd : D.IsPositive := by
    refine (isPositive_iff D).mpr ⟨?_,fun x => (mul_nonneg ht.1.le (sq_nonneg _)).trans (hp x)⟩
    have hPs : P.toLinearMap.IsSymmetric := by
      intro x y
      change ⟪P x,y⟫ = ⟪x,P y⟫
      rw [hP,hP,real_inner_smul_left,real_inner_smul_right,real_inner_comm x u.val,mul_comm]
    have hds := (unitDeriv_positive (ne_zero_of_mem_unit_sphere u)).isSymmetric
    exact (hA.isSymmetric.add (hds.smul (c := t) (by simp))).add hPs
  have hd' (x) (hx : x ≠ 0) : 0 < ⟪D x,x⟫ :=
    (mul_pos ht.1 (sq_pos_of_pos (norm_pos_iff.mpr hx))).trans_le (hp x)
  obtain ⟨T,hT,hprod⟩ := factor_definite hd hd'
  have hDu : D u.val = u.val := by
    simp [D,hP,unitDeriv_apply,hn,hu]
  have hTu : ‖T u.val‖ = 1 := by
    have hh := hprod u.val u.val
    rw [hDu,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hn] at hh
    nlinarith [norm_nonneg (T u.val)]
  refine ⟨T,hT,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [radius,comp_apply,comp_apply,adjoint_inner_left,unitDeriv_apply,hTu,
    inv_one,one_smul,one_pow,div_one,inner_sub_left,real_inner_smul_left,hprod,hprod,hprod,hDu]
  simp only [D,add_apply,inner_add_left,hP,real_inner_smul_left,add_sub_cancel_right]

noncomputable def testSpace (u : U n) (k : ℕ) :
    Submodule ℝ (CurvatureOp n k) :=
  Submodule.span ℝ {X | ∃ T : E n →L[ℝ] E n, Function.Injective T ∧ test T k u = X}

private theorem closed_submodule {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [FiniteDimensional ℝ M] (S : Submodule ℝ M) : IsClosed (S : Set M) :=
  S.isClosed_of_finiteDimensional

set_option maxHeartbeats 500000 in
theorem exterior_mem (u : U n) (k : ℕ) (hA : A.IsPositive) (hu : A u.val = 0) :
    (exteriorPower.map k A.toLinearMap).toContinuousLinearMap ∈ testSpace u k := by
  have hc : Continuous (fun t : ℝ => (exteriorPower.map k
      (A + t • unitDeriv u.val).toLinearMap).toContinuousLinearMap) :=
    (continuous_exteriorPower k).comp (show Continuous (fun t : ℝ => A + t • unitDeriv u.val)
      from by fun_prop)
  have ht := hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))
  have ht : Tendsto (fun t : ℝ => (exteriorPower.map k
      (A + t • unitDeriv u.val).toLinearMap).toContinuousLinearMap) (𝓝[>] 0)
      (𝓝 (exteriorPower.map k A.toLinearMap).toContinuousLinearMap) := by
    convert ht using 2
    simp
  have hclosed := closed_submodule (M := CurvatureOp n k) (testSpace u k)
  exact hclosed.mem_of_tendsto ht (by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with t ht ht'
    obtain ⟨T,hT,he⟩ := radius_approx u hA hu (show t ∈ Ioc (0:ℝ) 1 from ⟨ht,le_of_lt ht'⟩)
    exact Submodule.subset_span (show ∃ T : E n →L[ℝ] E n, Function.Injective T ∧
      test T k u = _ from ⟨T,hT,by rw [test,he]⟩))

end Dar.Boundary.Ellipsoid
