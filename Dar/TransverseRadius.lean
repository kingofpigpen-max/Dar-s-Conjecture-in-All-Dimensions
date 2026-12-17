module

public import Dar.TransverseContinuity
public import Dar.WedgePolynomial

@[expose] public section

/-!
# Compression of the area polynomial

A perturbation by a ball contributes the factor det(1 + t A).
It is enough to evaluate this determinant on the common range.
There it is the quotient det(R + t I) / det R.
-/

open Set Module
open scoped RealInnerProductSpace

namespace Dar.Transverse
open Prekopa

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {O : Set X} {A : X → Operator F} {x z : X}

theorem det_pos {B : Operator F} (hp : B.IsPositive) (hd : Definite B) :
    0 < LinearMap.det B.toLinearMap := by
  let e := PowerGap.basis hp.toLinearMap
  let b := PowerGap.eig hp.toLinearMap
  have hh : LinearMap.toMatrix e.toBasis e.toBasis B.toLinearMap = Matrix.diagonal b := by
    simpa only [Function.comp_def,RCLike.ofReal_real_eq_id,id_eq] using
      hp.isSymmetric.toMatrix_eigenvectorBasis rfl
  rw [← LinearMap.det_toMatrix e.toBasis,hh,Matrix.det_diagonal]
  apply Finset.prod_pos
  intro i _
  have hi := hd (e i) (e.orthonormal.ne_zero i)
  have he : B (e i) = b i • e i := hp.isSymmetric.apply_eigenvectorBasis rfl i
  simpa only [he,real_inner_smul_left,OrthonormalBasis.inner_eq_one,mul_one] using hi

private theorem cyclic {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] (B : F →ₗ[ℝ] G) (C : G →ₗ[ℝ] F) (t : ℝ) :
    LinearMap.det (1+t • (B ∘ₗ C)) = LinearMap.det (1+t • (C ∘ₗ B)) := by
  let b := Module.finBasis ℝ F
  let c := Module.finBasis ℝ G
  rw [← LinearMap.det_toMatrix c,← LinearMap.det_toMatrix b,map_add,map_add,
    LinearMap.toMatrix_one,LinearMap.toMatrix_one,map_smul,map_smul,
    LinearMap.toMatrix_comp c b c,LinearMap.toMatrix_comp b c b,← Matrix.smul_mul,
    ← Matrix.mul_smul,Matrix.det_one_add_mul_comm]

namespace Joint

theorem radius_definite (h : Joint O A) (hx : x ∈ O) (hz : z ∈ O) :
    Definite (radius (LinearMap.range (A x).toLinearMap) A z) := by
  let W := LinearMap.range (A x).toLinearMap
  have hr (a : W) : restrict W A z (radius W A z a) = a := by
    rw [← mul_apply_eq_comp,h.restrict_radius hx hz,one_apply_eq_self]
  intro v hv
  have hn : radius W A z v ≠ 0 := by
    intro he
    exact hv ((hr v).symm.trans (by rw [he,map_zero]))
  have hh := h.restrict_definite hx hz _ hn
  rw [hr,real_inner_comm] at hh
  exact hh

theorem radius_positive (h : Joint O A) (hx : x ∈ O) (hz : z ∈ O) :
    (radius (LinearMap.range (A x).toLinearMap) A z).IsPositive := by
  let W := LinearMap.range (A x).toLinearMap
  have hr (a : W) : restrict W A z (radius W A z a) = a := by
    rw [← mul_apply_eq_comp,h.restrict_radius hx hz,one_apply_eq_self]
  refine (ContinuousLinearMap.isPositive_iff _).mpr ⟨?_,?_⟩
  · intro v w
    have he : ⟪restrict W A z (radius W A z v),radius W A z w⟫ =
        ⟪radius W A z v,restrict W A z (radius W A z w)⟫ :=
      (h.restrict_positive W hz).isSymmetric _ _
    rw [hr,hr] at he
    exact he.symm
  · intro v
    by_cases hv : v = 0
    · simp [hv]
    exact (h.radius_definite hx hz v hv).le

theorem restrict_det (h : Joint O A) (hx : x ∈ O) (hz : z ∈ O) (t : ℝ) :
    let W := LinearMap.range (A x).toLinearMap
    LinearMap.det (1+t • (A z).toLinearMap) =
      LinearMap.det (1+t • (restrict W A z).toLinearMap) := by
  let W := LinearMap.range (A x).toLinearMap
  let B := W.orthogonalProjectionOnto.toLinearMap ∘ₗ (A z).toLinearMap
  have hh : W.subtype ∘ₗ B = (A z).toLinearMap := by
    ext v
    have hv : A z v ∈ W := by
      rw [show W = _ from h.range_eq hx hz]
      exact ⟨v,rfl⟩
    exact congrArg Subtype.val
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨A z v,hv⟩ : W))
  have he := cyclic W.subtype B t
  rw [hh] at he
  exact he

theorem radius_det (h : Joint O A) (hx : x ∈ O) (hz : z ∈ O) (t : ℝ) :
    let W := LinearMap.range (A x).toLinearMap
    LinearMap.det (1+t • (A z).toLinearMap) * LinearMap.det (radius W A z).toLinearMap =
      LinearMap.det ((radius W A z).toLinearMap+t • 1) := by
  let W := LinearMap.range (A x).toLinearMap
  have he : (restrict W A z).toLinearMap * (radius W A z).toLinearMap = 1 :=
    congrArg ContinuousLinearMap.toLinearMap (h.restrict_radius hx hz)
  dsimp only
  rw [h.restrict_det hx hz,← map_mul,add_mul,one_mul,smul_mul_assoc,he]

end Joint

end Dar.Transverse
