module

public import Dar.WedgePolynomial

@[expose] public section

/-!
# Determinant bounds for exterior norms

The squared norm of an exterior power is controlled by the
corresponding products of eigenvalues of the Gram operator. Adding
the identity before taking the determinant bounds all these products
at once, even for degenerate Gram operators.
-/

open LinearMap Set exteriorPower Module
open scoped RealInnerProductSpace

namespace Dar.Wedge
open PowerGap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {k : ℕ} {A B M S T : V →ₗ[ℝ] V}
  {c D h : ℝ}

theorem det_mono (hA : A.IsPositive) (hB : B.IsPositive)
    (he : ∀ v, ⟪A v,v⟫ ≤ ⟪B v,v⟫) : LinearMap.det A ≤ LinearMap.det B := by
  let m := finrank ℝ V
  let e := (stdOrthonormalBasis ℝ V).exteriorPower m
  let i : powersetCard (Fin m) m := ⟨Finset.univ,by simp⟩
  have hh := mono hA hB he (e i)
  rw [map_exteriorPower_finrank_eq_det_smul,map_exteriorPower_finrank_eq_det_smul,
    LinearMap.smul_apply,LinearMap.smul_apply,id_apply,real_inner_smul_left,
    real_inner_smul_left,real_inner_self_eq_norm_sq,e.norm_eq_one i,one_pow,mul_one,mul_one] at hh
  exact hh

private theorem det_expand (hA : A.IsPositive) (t : ℝ) :
    LinearMap.det (1+t • A) = ∏ i, (1 + t * eig hA i) := by
  let e := (basis hA).toBasis
  have he : toMatrix e e (1+t • A) = Matrix.diagonal (fun i => 1 + t * eig hA i) := by
    rw [map_add,toMatrix_one,map_smul]
    have hd : toMatrix e e A = Matrix.diagonal (eig hA) := by
      simpa only [Function.comp_def,RCLike.ofReal_real_eq_id,id_eq] using
        hA.isSymmetric.toMatrix_eigenvectorBasis rfl
    rw [hd]
    ext i j
    by_cases hi : i = j <;> simp [hi]
  rw [← det_toMatrix e,he,Matrix.det_diagonal]

private theorem entry_le_det (hA : A.IsPositive) (hh : 0 < h)
    (I : powersetCard (Fin (finrank ℝ V)) k) :
    entry (eig hA) I ≤ h^k * LinearMap.det (1+h⁻¹ • A) := by
  let f := powersetCard.ofFinEmbEquiv.symm I
  let d := fun i => 1 + h⁻¹ * eig hA i
  have hf (i) : 1 ≤ d i :=
    le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hh.le) (eig_nonneg hA i))
  have he (i) : eig hA i ≤ h * d i := by
    rw [show d i = _ from rfl,mul_add,mul_one,← mul_assoc,mul_inv_cancel₀ hh.ne',one_mul]
    exact le_add_of_nonneg_left hh.le
  rw [det_expand hA]
  refine (Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => eig_nonneg hA (f i))
    (fun i _ => he (f i))).trans ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← Finset.prod_image f.injective.injOn]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod_of_subset_of_one_le₀
    (Finset.subset_univ _) (fun i _ => zero_le_one.trans (hf i))
    (fun i _ _ => hf i)) (pow_nonneg hh.le k)

theorem inner_le_det (hA : A.IsPositive) (hh : 0 < h) (x : ⋀[ℝ]^k V) :
    ⟪exteriorPower.map k A x,x⟫ ≤ h^k * LinearMap.det (1+h⁻¹ • A) * ‖x‖^2 := by
  let T := (basis hA).repr.toLinearEquiv.toLinearMap
  have hT (y : V) (i) : T y i = ⟪y,basis hA i⟫ := by
    change (basis hA).repr y i = _
    rw [OrthonormalBasis.repr_apply_apply,real_inner_comm]
  have he (y : V) : ⟪A y,y⟫ = ∑ i, (T y i)^2 * eig hA i := by
    simp_rw [hT]
    exact (eval_id hA y).symm
  have hf (y : V) : ⟪(LinearMap.id (R := ℝ)) y,y⟫ = ∑ i, (T y i)^2 * 1 := by
    simp_rw [hT,mul_one,(basis hA).sum_sq_inner_left,id_apply,real_inner_self_eq_norm_sq]
  have hid := expression LinearMap.IsSymmetric.id hf x
  rw [map_id,id_apply,real_inner_self_eq_norm_sq] at hid
  rw [expression hA.isSymmetric he,hid,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro I _
  rw [show entry (fun _ => (1:ℝ)) I = 1 from by simp [entry],mul_one,mul_comm _ ((coords k T x I)^2)]
  exact mul_le_mul_of_nonneg_left (entry_le_det hA hh I) (sq_nonneg _)

theorem norm_sq_det (M : V →ₗ[ℝ] V) (hh : 0 < h) (k : ℕ) :
    ‖(exteriorPower.map k M).toContinuousLinearMap‖^2 ≤
      h^k * LinearMap.det (1+h⁻¹ • (adjoint M ∘ₗ M)) := by
  have hM := LinearMap.isPositive_adjoint_comp_self M
  have hp := positive_det hM (inv_nonneg.mpr hh.le)
  refine (Real.le_sqrt (norm_nonneg (exteriorPower.map k M).toContinuousLinearMap)
      (mul_nonneg (pow_nonneg hh.le k) hp.le)).mp ?_
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  have he := congruence (A := adjoint M ∘ₗ M) M (LinearMap.id (R := ℝ))
    (fun v w => adjoint_inner_left M w (M v)) x x
  rw [map_id,id_apply,real_inner_self_eq_norm_sq] at he
  have hi := inner_le_det hM hh x
  rw [he] at hi
  simpa only [Real.sqrt_mul (show 0 ≤ h^k * LinearMap.det (1+h⁻¹ • (adjoint M ∘ₗ M))
      from by positivity),Real.sqrt_sq (norm_nonneg x)] using! Real.le_sqrt_of_sq_le hi

theorem root_symm (hS : S.IsPositive) : (root hS).IsSymmetric := by
  intro x y
  change ⟪∑ i, (Real.sqrt (eig hS i) * ⟪x,basis hS i⟫) • basis hS i,y⟫ =
    ⟪x,∑ i, (Real.sqrt (eig hS i) * ⟪y,basis hS i⟫) • basis hS i⟫
  rw [sum_inner,inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm (basis hS i) y]
  ring

theorem root_comp (hS : S.IsPositive) : root hS ∘ₗ root hS = S := by
  have he (x : V) : ⟪S x,x⟫ = ⟪(LinearMap.id (R := ℝ)) (root hS x),root hS x⟫ := by
    rw [id_apply,real_inner_self_eq_norm_sq]
    exact (project_norm hS x).symm
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  rw [LinearMap.comp_apply,root_symm hS (root hS x) y]
  exact (polarized _ _ hS.isSymmetric LinearMap.IsSymmetric.id he x y).symm

theorem norm_sq_one (hS : S.IsPositive) (hA : A.IsPositive) (hh : 0 < h) (k : ℕ) :
    ‖(exteriorPower.map k (root hS ∘ₗ A)).toContinuousLinearMap‖^2 ≤
      h^k * LinearMap.det (1+h⁻¹ • (A ∘ₗ S ∘ₗ A)) := by
  have he := norm_sq_det (root hS ∘ₗ A) hh k
  rwa [adjoint_comp,(root_symm hS).adjoint_eq,hA.isSymmetric.adjoint_eq,
    LinearMap.comp_assoc,← LinearMap.comp_assoc A (root hS) (root hS),root_comp] at he

omit [FiniteDimensional ℝ V] in
theorem scale_map (A : V →ₗ[ℝ] V) (c : ℝ) (k : ℕ) :
    exteriorPower.map k (c • A) = c^k • exteriorPower.map k A := by
  apply LinearMap.ext
  intro x
  have hx : x ∈ Submodule.span ℝ (Set.range (ιMulti ℝ k (M := V))) := by simp [ιMulti_span]
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul t x _ hx => rw [map_smul,map_smul,hx]
  | mem x hx =>
    obtain ⟨v,rfl⟩ := hx
    rw [LinearMap.smul_apply,map_apply_ιMulti,map_apply_ιMulti]
    simp only [Function.comp_def,LinearMap.smul_apply]
    rw [AlternatingMap.map_smul_univ]
    simp

theorem norm_map_le (hM : ‖M.toContinuousLinearMap‖ ≤ D) (k : ℕ) :
    ‖(exteriorPower.map k M).toContinuousLinearMap‖ ≤ D^k := by
  have hD := (norm_nonneg _).trans hM
  have hm : ∀ x : V, ⟪(adjoint M ∘ₗ M) x,x⟫ ≤ ⟪(D^2 • (LinearMap.id (R := ℝ) (M := V))) x,x⟫ := by
    intro x
    rw [LinearMap.comp_apply,adjoint_inner_left,real_inner_self_eq_norm_sq,
      LinearMap.smul_apply,id_apply,real_inner_smul_left,real_inner_self_eq_norm_sq,←mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((M.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hM (norm_nonneg _))) 2
  have hp : (D^2 • (LinearMap.id (R := ℝ) (M := V))).IsPositive :=
    LinearMap.isPositive_one.smul_of_nonneg (sq_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg hD k)
  intro x
  have he := congruence (A := adjoint M ∘ₗ M) M (LinearMap.id (R := ℝ))
    (fun v w => adjoint_inner_left M w (M v)) x x
  rw [map_id,id_apply,real_inner_self_eq_norm_sq] at he
  have hb := mono (isPositive_adjoint_comp_self M) hp hm x
  rw [he,scale_map,map_id,LinearMap.smul_apply,id_apply,real_inner_smul_left,
    real_inner_self_eq_norm_sq,← pow_mul,mul_comm 2 k,pow_mul,←mul_pow] at hb
  exact le_of_sq_le_sq hb (mul_nonneg (pow_nonneg hD k) (norm_nonneg _))

theorem norm_sq_right (hB : B.IsPositive) (hT : T.IsPositive) (hh : 0 < h) (k : ℕ) :
    ‖(exteriorPower.map k (B ∘ₗ root hT)).toContinuousLinearMap‖^2 ≤
      h^k * LinearMap.det (1+h⁻¹ • (B ∘ₗ T ∘ₗ B)) := by
  have he := norm_sq_det (B ∘ₗ root hT) hh k
  rwa [cyclic_det,adjoint_comp,(root_symm hT).adjoint_eq,hB.isSymmetric.adjoint_eq,
    LinearMap.comp_assoc,← LinearMap.comp_assoc B (root hT) (root hT),root_comp] at he

private theorem norm_comp_le (A B : V →ₗ[ℝ] V) (k : ℕ) :
    ‖(exteriorPower.map k (A ∘ₗ B)).toContinuousLinearMap‖ ≤
      ‖(exteriorPower.map k A).toContinuousLinearMap‖ *
        ‖(exteriorPower.map k B).toContinuousLinearMap‖ := by
  rw [exteriorPower.map_comp]
  exact ContinuousLinearMap.opNorm_comp_le (exteriorPower.map k A).toContinuousLinearMap
    (exteriorPower.map k B).toContinuousLinearMap

theorem norm_sq_two (hS : S.IsPositive) (hA : A.IsPositive) (hB : B.IsPositive)
    (hT : T.IsPositive) (hh : 0 < h) (hM : ‖M.toContinuousLinearMap‖ ≤ D) (k : ℕ) :
    ‖(exteriorPower.map k (root hS ∘ₗ A ∘ₗ M ∘ₗ B ∘ₗ root hT)).toContinuousLinearMap‖^2 ≤
      (D*h)^(2*k) * LinearMap.det (1+h⁻¹ • (A ∘ₗ S ∘ₗ A)) *
        LinearMap.det (1+h⁻¹ • (B ∘ₗ T ∘ₗ B)) := by
  have hL := norm_sq_one hS hA hh k
  have hR := norm_sq_right hB hT hh k
  have hw := (norm_comp_le (root hS ∘ₗ A) (M ∘ₗ B ∘ₗ root hT) k).trans
    (mul_le_mul_of_nonneg_left ((norm_comp_le M (B ∘ₗ root hT) k).trans
      (mul_le_mul_of_nonneg_right (norm_map_le hM k)
        (norm_nonneg (exteriorPower.map k (B ∘ₗ root hT)).toContinuousLinearMap)))
      (norm_nonneg (exteriorPower.map k (root hS ∘ₗ A)).toContinuousLinearMap))
  have hn := pow_le_pow_left₀ (norm_nonneg
    (exteriorPower.map k ((root hS ∘ₗ A) ∘ₗ M ∘ₗ B ∘ₗ root hT)).toContinuousLinearMap) hw 2
  rw [mul_pow,mul_pow] at hn
  refine (hn.trans (mul_le_mul hL (mul_le_mul_of_nonneg_left hR (sq_nonneg _))
    (by positivity) ((sq_nonneg _).trans hL))).trans_eq ?_
  rw [mul_pow,pow_mul,pow_mul]
  ring

theorem det_scale_le (hA : A.IsPositive) (hB : B.IsPositive) (hS : S.IsPositive)
    (hc : ∀ x, ‖A x‖^2 ≤ c * ‖B x‖^2) :
    LinearMap.det (1+A ∘ₗ S ∘ₗ A) ≤
      (max 1 c)^(finrank ℝ V) * LinearMap.det (1+B ∘ₗ S ∘ₗ B) := by
  let R := root hS
  have he (F : V →ₗ[ℝ] V) (hF : F.IsPositive) :
      LinearMap.det (1+F ∘ₗ S ∘ₗ F) =
      LinearMap.det (1+adjoint (F ∘ₗ R) ∘ₗ (F ∘ₗ R)) := by
    have h := cyclic_det (F ∘ₗ R) (adjoint (F ∘ₗ R)) 1
    rw [one_smul,one_smul] at h
    refine Eq.trans ?_ h
    unfold R
    rw [adjoint_comp,(root_symm hS).adjoint_eq,hF.isSymmetric.adjoint_eq,
      LinearMap.comp_assoc,← LinearMap.comp_assoc F (root hS) (root hS),root_comp]
  have hm : 1 ≤ max 1 c := le_max_left _ _
  rw [he A hA,he B hB,← LinearMap.det_smul]
  apply det_mono (isPositive_one.add (isPositive_adjoint_comp_self _))
    ((isPositive_one.add (isPositive_adjoint_comp_self _)).smul_of_nonneg (zero_le_one.trans hm))
  intro x
  simp only [LinearMap.smul_apply,LinearMap.add_apply,show (1 : V →ₗ[ℝ] V) x = x from rfl,real_inner_smul_left,
    inner_add_left,LinearMap.comp_apply,adjoint_inner_left,real_inner_self_eq_norm_sq,mul_add]
  exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) hm)
    ((hc (R x)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))

end Dar.Wedge
