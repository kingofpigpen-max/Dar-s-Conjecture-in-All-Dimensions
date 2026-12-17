module

public import Dar.WedgeNorm
public import Dar.Competitor
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

/-!
# Smooth square roots of covariance operators

Squaring is locally invertible at a positive definite endomorphism.
In a principal frame its derivative multiplies the (i,j) entry by
the sum of two positive eigenvalues. This also gives the relative
bound for derivatives of the positive square root.
-/

open Module Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

namespace Dar.Gibbs
open Competitor

variable {n : ℕ} {A B M : E n →L[ℝ] E n}

open Classical in
noncomputable def root (A : E n →L[ℝ] E n) : E n →L[ℝ] E n :=
  if hp : A.IsPositive then
    (PowerGap.root ((ContinuousLinearMap.isPositive_toLinearMap_iff A).mpr hp)).toContinuousLinearMap
  else 0

theorem root_sq (hp : A.IsPositive) : (root A).comp (root A) = A := by
  have h := (ContinuousLinearMap.isPositive_toLinearMap_iff A).mpr hp
  rw [root,dite_eq_left hp]
  ext x : 1
  exact DFunLike.congr_fun (Wedge.root_comp h) x

theorem root_pos (hp : A.IsPositive) : (root A).IsPositive := by
  have h := (ContinuousLinearMap.isPositive_toLinearMap_iff A).mpr hp
  rw [root,dite_eq_left hp,ContinuousLinearMap.isPositive_iff]
  refine ⟨Wedge.root_symm h,fun x => ?_⟩
  change 0 ≤ ⟪∑ i, (Real.sqrt (PowerGap.eig h i) * ⟪x,PowerGap.basis h i⟫) •
    PowerGap.basis h i,x⟫
  rw [sum_inner]
  apply Finset.sum_nonneg
  intro i _
  rw [real_inner_smul_left,real_inner_comm (PowerGap.basis h i) x,mul_assoc,← sq]
  positivity

theorem root_invertible (hp : A.IsPositive) (hi : A.IsInvertible) :
    (root A).IsInvertible := by
  have hh : Function.Injective (root A).toLinearMap := by
    intro x y h
    apply hi.injective
    rw [←root_sq hp,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
    exact congrArg (root A) h
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hh)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hh)),rfl⟩

theorem root_norm (hp : A.IsPositive) (x : E n) : ‖root A x‖^2 = ⟪A x,x⟫ := by
  have hs := (ContinuousLinearMap.isPositive_iff _).mp (root_pos hp)
  rw [←real_inner_self_eq_norm_sq]
  have hh : ⟪root A (root A x),x⟫ = ⟪root A x,root A x⟫ := hs.1 (root A x) x
  rw [←hh,←ContinuousLinearMap.comp_apply,root_sq hp]

theorem inner_strict (hp : A.IsPositive) (hi : A.IsInvertible)
    {x : E n} (hx : x ≠ 0) : 0 < ⟪A x,x⟫ := by
  rw [←root_norm hp]
  exact sq_pos_of_pos (norm_pos_iff.mpr fun h =>
    hx ((root_invertible hp hi).injective (h.trans (map_zero _).symm)))

private theorem strict_near (hp : A.IsPositive) (hi : A.IsInvertible) :
    ∀ᶠ B in 𝓝 A, ∀ x : E n, x ≠ 0 → 0 < ⟪B x,x⟫ := by
  obtain ⟨ε,hε,he⟩ := (isCompact_sphere (0 : E n) 1).exists_forall_le'
    (f := fun x => ⟪A x,x⟫) (by fun_prop) (a := 0) (fun x hx =>
      inner_strict hp hi (ne_zero_of_mem_unit_sphere ⟨x,hx⟩))
  filter_upwards [ball_mem_nhds A hε] with B hB
  have hb : ‖B-A‖ < ε := by rwa [← dist_eq_norm]
  have ht (y : E n) (hy : ‖y‖ = 1) : 0 < ⟪B y,y⟫ := by
    have h : ‖⟪(B-A) y,y⟫‖ ≤ ‖B-A‖ := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [hy,mul_one]
      simpa [hy] using (B-A).le_opNorm y
    rw [_root_.sub_apply,inner_sub_left,Real.norm_eq_abs] at h
    linarith [neg_le_abs (⟪B y,y⟫-⟪A y,y⟫),he y (mem_sphere_zero_iff_norm.mpr hy)]
  intro x hx
  have h := ht _ (NormedSpace.norm_normalize_eq_one_iff.mpr hx)
  rw [NormedSpace.normalize,map_smul,real_inner_smul_left,real_inner_smul_right] at h
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h (by positivity)) (by positivity)

private theorem sylvester_zero (hA : A.IsPositive) (hB : ∀ x : E n, x ≠ 0 → 0 < ⟪B x,x⟫)
    (h : B.comp M + M.comp A = 0) : M = 0 := by
  have hp := (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr hA
  apply ContinuousLinearMap.coe_injective
  apply (PowerGap.basis hp).toBasis.ext
  intro i
  let x := PowerGap.basis hp i
  have he : A x = PowerGap.eig hp i • x := hp.isSymmetric.apply_eigenvectorBasis rfl i
  have hm : B (M x) + M (A x) = 0 := DFunLike.congr_fun h x
  change M x = 0
  by_contra hn
  rw [he,map_smul] at hm
  have ht := congrArg (fun z => ⟪z,M x⟫) hm
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,inner_zero_left] at ht
  exact (add_pos_of_pos_of_nonneg (hB _ hn)
    (mul_nonneg (PowerGap.eig_nonneg hp i) (sq_nonneg _))).ne ht.symm

private theorem strict_unique (hA : A.IsPositive)
    (hB : ∀ x : E n, x ≠ 0 → 0 < ⟪B x,x⟫)
    (he : B.comp B = A.comp A) : A = B := by
  apply sub_eq_zero.mp
  apply sylvester_zero hA hB
  rw [ContinuousLinearMap.comp_sub,ContinuousLinearMap.sub_comp,he]
  abel

private noncomputable def square (A : E n →L[ℝ] E n) := A.comp A

private theorem square_equiv (hp : A.IsPositive) (hi : A.IsInvertible) :
    ∃ e : (E n →L[ℝ] E n) ≃L[ℝ] (E n →L[ℝ] E n),
      HasFDerivAt square e.toContinuousLinearMap A := by
  let D := fderiv ℝ square A
  have hd := (hasFDerivAt_id A).clm_comp (hasFDerivAt_id A)
  have he (X : E n →L[ℝ] E n) : D X = A.comp X + X.comp A :=
    DFunLike.congr_fun hd.fderiv X
  have hinj : Function.Injective D.toLinearMap := by
    intro X Y h
    apply sub_eq_zero.mp
    apply sylvester_zero hp (fun _ hx => inner_strict hp hi hx)
    rw [←he,map_sub]
    exact sub_eq_zero.mpr h
  let e := ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj))
  exact ⟨e,hd.differentiableAt.hasFDerivAt⟩

/-- Locally the positive square root is the restriction of a smooth
map on the whole operator space. -/
theorem exists_smooth_root_at (hp : A.IsPositive) (hi : A.IsInvertible) :
    ∃ f : (E n →L[ℝ] E n) → (E n →L[ℝ] E n), ContDiffAt ℝ ∞ f A ∧
      ∀ᶠ B in 𝓝 A, B.IsPositive → f B = root B := by
  let a := root A
  have ha := root_pos hp
  have hb := root_invertible hp hi
  obtain ⟨e,he⟩ := square_equiv ha hb
  have h₀ : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hs : ContDiffAt ℝ ∞ square a := contDiffAt_id.clm_comp contDiffAt_id
  have hf := hs.hasStrictFDerivAt he h₀
  have hA : square a = A := root_sq hp
  refine ⟨hs.localInverse he h₀,?_,?_⟩
  · rw [← hA]
    exact hs.to_localInverse he h₀
  · rw [← hA]
    filter_upwards [hf.eventually_right_inverse,
      hf.localInverse_tendsto.eventually (strict_near ha hb)] with B heq hB hpos
    exact (strict_unique (root_pos hpos) hB (heq.trans (root_sq hpos).symm)).symm

variable {V : E n → E n →L[ℝ] E n}

theorem smooth_root (hv : ContDiff ℝ ∞ V)
    (hp : ∀ u, (V u).IsPositive) (hi : ∀ u, (V u).IsInvertible) :
    ContDiff ℝ ∞ (fun u => root (V u)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  obtain ⟨f,hf,he⟩ := exists_smooth_root_at (hp u) (hi u)
  apply (hf.comp u hv.contDiffAt).congr_of_eventuallyEq
  filter_upwards [(hv.continuous.tendsto u).eventually he] with y hy
  exact (hy (hp y)).symm

private theorem frame_norm_bound {C : ℝ} (hc : 0 ≤ C)
    (e : OrthonormalBasis (Fin (finrank ℝ (E n))) ℝ (E n))
    (he : ∀ i j, |⟪M (e i),e j⟫| ≤ C) (z : E n) :
    ‖M z‖ ≤ n * C * ‖z‖ := by
  have ht (j) : ⟪M z,e j⟫ ^ 2 ≤ ‖z‖^2 * (n * C^2) := by
    have heq : ⟪M z,e j⟫ = ∑ i, ⟪z,e i⟫ * ⟪M (e i),e j⟫ := by
      conv_lhs => rw [← e.sum_repr z]
      rw [map_sum,sum_inner]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_smul,real_inner_smul_left,e.repr_apply_apply,real_inner_comm (e i) z]
    rw [heq]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [e.sum_sq_inner_left]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      sq_le_sq.mpr ((he i j).trans (le_abs_self C)))
    simpa [E] using h₁
  apply le_of_sq_le_sq _ (by positivity)
  rw [←e.sum_sq_inner_left (M z)]
  refine (Finset.sum_le_sum (fun j _ => ht j)).trans_eq ?_
  simp [E]
  ring

theorem relative_bound (hp : A.IsPositive) (hi : A.IsInvertible) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x y, |⟪A (M x)+M (A x),y⟫| ≤ C * ‖A x‖ * ‖A y‖) (z : E n) :
    ‖A.inverse (M z)‖ ≤ n * C * ‖z‖ := by
  let hA := (ContinuousLinearMap.isPositive_toLinearMap_iff _).mpr hp
  let e := PowerGap.basis hA
  let a := PowerGap.eig hA
  have he (i) : A (e i) = a i • e i := hA.isSymmetric.apply_eigenvectorBasis rfl i
  have ha (i) : 0 < a i := by
    have ht := inner_strict hp hi (show e i ≠ 0 from e.toBasis.ne_zero i)
    rwa [he,real_inner_smul_left,real_inner_self_eq_norm_sq,e.norm_eq_one,one_pow,mul_one] at ht
  have hi' (i) : ‖A (e i)‖ = a i := by
    rw [he,norm_smul,e.norm_eq_one,mul_one,Real.norm_of_nonneg (ha i).le]
  apply frame_norm_bound (M := A.inverse.comp M) hc e _ z
  intro i j
  let b := A.inverse (M (e i))
  have hb : M (e i) = A b := hi.inverse_apply_eq.mp rfl
  have hf (v) : ⟪A v,e j⟫ = a j * ⟪v,e j⟫ := by
    have hx : ⟪A v,e j⟫ = ⟪v,A (e j)⟫ := hA.isSymmetric v (e j)
    rw [hx,he,real_inner_smul_right]
  have hc' := h (e i) (e j)
  rw [hi',hi',inner_add_left,hf,he i,map_smul,real_inner_smul_left,hb,hf,
    ← add_mul,abs_mul,abs_mul,abs_of_pos (add_pos (ha j) (ha i)),abs_of_pos (ha j)] at hc'
  change |⟪b,e j⟫| ≤ C
  apply le_of_mul_le_mul_left _ (mul_pos (add_pos (ha j) (ha i)) (ha j))
  rw [mul_assoc]
  refine hc'.trans ?_
  have := mul_nonneg hc (sq_nonneg (a j))
  nlinarith

theorem deriv_bound (hv : ContDiff ℝ ∞ V)
    (hp : ∀ u, (V u).IsPositive) (hi : ∀ u, (V u).IsInvertible)
    {u η : E n} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ x y, |⟪fderiv ℝ V u η x,y⟫| ≤ C * ‖root (V u) x‖ * ‖root (V u) y‖)
    (z : E n) :
    ‖(root (V u)).inverse (fderiv ℝ (fun i => root (V i)) u η z)‖ ≤ n * C * ‖z‖ := by
  let R := fun i => root (V i)
  have hr : DifferentiableAt ℝ R u :=
    (smooth_root hv hp hi).differentiable (by simp) u
  have hd := hr.hasFDerivAt.clm_comp hr.hasFDerivAt
  rw [show (fun i => (R i).comp (R i)) = V from funext fun i => root_sq (hp i)] at hd
  rw [hd.fderiv] at h
  exact relative_bound (M := fderiv ℝ R u η) (root_pos (hp u))
    (root_invertible (hp u) (hi u)) hc h z

end Dar.Gibbs
