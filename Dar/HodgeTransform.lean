module

public import Dar.HodgePair

@[expose] public section

/-!
# Change of variables in complementary degree

The pairing of transformed complementary forms picks up the
determinant of the transformation. Consequently the same fixed
Hodge isometry handles an entire field of invertible maps.
-/

open Set Module exteriorPower
open scoped RealInnerProductSpace

namespace Dar.Hodge

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {k l m : ℕ}

theorem top_det (hm : m = finrank ℝ F) (g : ↥(⋀[ℝ]^m F) →ₗ[ℝ] ℝ)
    (A : F →ₗ[ℝ] F) (v : ⋀[ℝ]^m F) :
    g (exteriorPower.map m A v) = LinearMap.det A * g v := by
  subst m
  let n := finrank ℝ F
  let b := Module.finBasis ℝ F
  have hv : v ∈ Submodule.span ℝ (range (ιMulti ℝ n (M := F))) := by simp [ιMulti_span,n]
  induction hv using Submodule.span_induction with
  | zero => simp
  | add x y _ _ a b => simp only [map_add,a,b,mul_add]
  | smul c x _ a => simp only [map_smul,smul_eq_mul,a,mul_left_comm]
  | mem x hx =>
    obtain ⟨u,rfl⟩ := hx
    rw [exteriorPower.map_apply_ιMulti]
    let G := g.compAlternatingMap (ιMulti ℝ n (M := F))
    change G (A ∘ u) = LinearMap.det A * G u
    rw [AlternatingMap.eq_smul_basis_det b G,smul_apply,
      smul_apply,b.det_comp,smul_eq_mul,smul_eq_mul]
    ring

omit [FiniteDimensional ℝ F] in
private theorem map_wedge (A : F →ₗ[ℝ] F) (x : ⋀[ℝ]^k F) (y : ⋀[ℝ]^l F) :
    exteriorPower.map (k+l) A (exteriorPower.wedge ℝ F k l x y) =
      exteriorPower.wedge ℝ F k l (exteriorPower.map k A x) (exteriorPower.map l A y) := by
  apply Subtype.ext
  simp only [exteriorPower.coe_map,exteriorPower.wedge,DirectSum.gMulLHom_apply_apply,
    SetLike.coe_gMul,map_mul]

theorem det_pair (h : k+l = finrank ℝ F) (A : F →ₗ[ℝ] F) (x : ⋀[ℝ]^k F) (y : ⋀[ℝ]^l F) :
    ⟪dual h (exteriorPower.map k A x),exteriorPower.map l A y⟫ =
      LinearMap.det A * ⟪dual h x,y⟫ := by
  rw [dual_pair,dual_pair,wedgePairing,LinearMap.compr₂_apply,LinearMap.compr₂_apply,
    ← map_wedge]
  exact top_det h _ _ _

theorem transform (h : k+l = finrank ℝ F) {A B : F →L[ℝ] F} (hi : A*B = 1)
    (v : ⋀[ℝ]^k F) :
    ⟪Prekopa.wedge l A (dual h v),dual h v⟫ =
      LinearMap.det A.toLinearMap * ⟪Prekopa.wedge k B v,v⟫ := by
  have he := det_pair h A.toLinearMap (exteriorPower.map k B.toLinearMap v) (dual h v)
  have hh : A.toLinearMap ∘ₗ B.toLinearMap = LinearMap.id :=
    congrArg ContinuousLinearMap.toLinearMap hi
  rw [← LinearMap.comp_apply,← exteriorPower.map_comp,hh,exteriorPower.map_id,
    LinearMap.id_apply,dual_inner,real_inner_comm] at he
  exact he

end Dar.Hodge
