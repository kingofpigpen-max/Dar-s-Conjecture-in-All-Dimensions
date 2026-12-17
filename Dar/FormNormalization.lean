module

public import Dar.FormFluxCoordinates
public import Mathlib.Analysis.InnerProductSpace.Spectrum

@[expose] public section

/-!
# Normalization of the projective metric

A positive definite Hessian admits a normalizing frame. The determinant
of its coordinate matrix accounts for the density in the divergence
and first variation formulas.
-/

open Module ContinuousLinearMap
open scoped RealInnerProductSpace

namespace Dar.Forms.Projective

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {F H : V → ℝ} {x : V} {A : V →L[ℝ] V}

theorem normalized_iff :
    (∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫) ↔
    (adjoint A).comp ((tensor F H x).comp A) = .id ℝ V := by
  constructor
  · intro h
    ext v
    apply ext_inner_right ℝ
    intro w
    rw [comp_apply,adjoint_inner_left,comp_apply,tensor_inner,h,id_apply]
  · intro h v w
    rw [← tensor_inner,← adjoint_inner_left]
    change ⟪((adjoint A).comp ((tensor F H x).comp A)) v,w⟫ = _
    rw [h,id_apply]

theorem normalized_invertible (hg : ∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫) :
    A.IsInvertible := by
  have hi : Function.Injective A := by
    intro v w hvw
    apply ext_inner_right ℝ
    intro z
    rw [← hg v z,← hg w z,hvw]
  exact ⟨(LinearEquiv.ofInjectiveEndo A.toLinearMap hi).toContinuousLinearEquiv,rfl⟩

theorem exists_normalized (hH : ContDiffAt ℝ 2 H x)
    (hp : ∀ v : V, v ≠ 0 → 0 < metric F H x v v) :
    ∃ A : V →L[ℝ] V, ∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫ := by
  let M := tensor F H x
  have hs : M.toLinearMap.IsSymmetric := by
    intro v w
    change ⟪tensor F H x v,w⟫ = ⟪v,tensor F H x w⟫
    rw [real_inner_comm (tensor F H x w) v,tensor_inner,tensor_inner,symmetric hH]
  let e := hs.eigenvectorBasis (n := finrank ℝ V) rfl
  let a := hs.eigenvalues (n := finrank ℝ V) rfl
  have he (i) : M (e i) = a i • e i := hs.apply_eigenvectorBasis rfl i
  have hpos (i) : 0 < a i := by
    have h := hp (e i) (e.orthonormal.ne_zero i)
    rw [← tensor_inner] at h
    change 0 < ⟪M (e i),e i⟫ at h
    simpa [he,real_inner_smul_left,orthonormal_iff_ite.mp e.orthonormal] using h
  let D : V →L[ℝ] V := (e.toBasis.constr ℝ
    (fun i => (Real.sqrt (a i))⁻¹ • e i)).toContinuousLinearMap
  have hd (i) : D (e i) = (Real.sqrt (a i))⁻¹ • e i := by
    exact e.toBasis.constr_basis ℝ (fun j => (Real.sqrt (a j))⁻¹ • e j) i
  have hij (i j) : ⟪M (D (e i)),D (e j)⟫ = ⟪e i,e j⟫ := by
    rw [hd,hd,map_smul,he,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
      orthonormal_iff_ite.mp e.orthonormal]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl]
      have hne := (Real.sqrt_pos.mpr (hpos i)).ne'
      field_simp
      exact (Real.sq_sqrt (hpos i).le).symm
    simp [h]
  refine ⟨D,normalized_iff.mpr ?_⟩
  suffices h : ((adjoint D).comp (M.comp D)).toLinearMap = LinearMap.id by
    exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun h v
  apply e.toBasis.ext
  intro i
  change (adjoint D) (M (D (e i))) = e i
  apply ext_inner_right ℝ
  intro w
  rw [← e.sum_repr' w]
  simp only [inner_sum,real_inner_smul_right,adjoint_inner_left,map_smul,hij]

variable (b : OrthonormalBasis (Fin (n+1)) ℝ V)

theorem normalized_det (hg : ∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫) :
    (components b A).det ^ 2 * (components b (tensor F H x)).det = 1 := by
  have h := congrArg (fun L => (components b L).det) (normalized_iff.mp hg)
  simp only [components_comp,components_adjoint,components_id,Matrix.det_one,
    Matrix.det_mul,Matrix.det_transpose] at h
  rw [← h]
  ring

theorem normalized_det_pos (hg : ∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫) :
    0 < (components b (tensor F H x)).det := by
  have h := normalized_det b hg
  by_contra! hle
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle)) (h.symm ▸ zero_lt_one)

end

end Dar.Forms.Projective
