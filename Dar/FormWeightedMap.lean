module

public import Dar.FormVariation

@[expose] public section

/-!
# The determinant-weighted pairing on ambient exterior vectors

Pullback by a rectangular map acts on the representing vector by the
exterior power of the adjoint. Inserting the inverse of the metric on
the parameter space therefore gives an operator on the ambient space.
-/

open Module TauCeti ContinuousLinearMap exteriorPower
open scoped RealInnerProductSpace

namespace Dar.Forms

variable {V W ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {k : ℕ}

theorem form_pullback_inner (T : V →L[ℝ] W) (v : ⋀[ℝ]^k W) (z : ⋀[ℝ]^k V) :
    ⟪(alternatingFormEquiv V k).symm
      ((alternatingFormEquiv W k v).compContinuousLinearMap T),z⟫ =
        ⟪v,exteriorPower.map k T.toLinearMap z⟫ := by
  have hz : z ∈ Submodule.span ℝ (Set.range (ιMulti ℝ k (M := V))) := by simp [ιMulti_span]
  induction hz using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hx hy => simp only [map_add,inner_add_right,hx,hy]
  | smul c _ _ hx => simp only [map_smul,real_inner_smul_right,hx]
  | mem _ hx =>
    obtain ⟨x,rfl⟩ := hx
    rw [inner_alternatingFormEquiv_symm_ιMulti,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,alternatingFormEquiv_apply,
      exteriorPower.map_apply_ιMulti]
    rfl

theorem form_pullback_map (T : V →L[ℝ] W) (v : ⋀[ℝ]^k W) :
    (alternatingFormEquiv V k).symm
      ((alternatingFormEquiv W k v).compContinuousLinearMap T) =
        exteriorPower.map k (adjoint T).toLinearMap v := by
  apply (alternatingFormEquiv V k).injective
  rw [LinearEquiv.apply_symm_apply]
  have hv : v ∈ Submodule.span ℝ (Set.range (ιMulti ℝ k (M := W))) := by simp [ιMulti_span]
  induction hv using Submodule.span_induction with
  | zero => ext; simp
  | add x y _ _ hx hy =>
    simp only [map_add,← hx,← hy]
    rfl
  | smul c x _ hx =>
    simp only [map_smul,← hx]
    rfl
  | mem _ hx =>
    obtain ⟨x,rfl⟩ := hx
    ext z
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,exteriorPower.map_apply_ιMulti,
      alternatingFormEquiv_ιMulti_apply,alternatingFormEquiv_ιMulti_apply]
    simp only [Function.comp_apply,coe_coe,adjoint_inner_left]

theorem weightedPair_map [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ V)
    (R : V →L[ℝ] V) (T : V →L[ℝ] W) (v : ⋀[ℝ]^k W) :
    let ξ := (alternatingFormEquiv W k v).compContinuousLinearMap T
    weightedPair b R ξ ξ =
      R.det * ⟪exteriorPower.map k (T.comp (R.inverse.comp (adjoint T))).toLinearMap v,v⟫ := by
  have he : components b R = LinearMap.toMatrix b.toBasis b.toBasis R.toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix_apply,← Module.Basis.coord_apply,b.toBasis_coord_real]
    rfl
  dsimp only
  rw [weightedPair,he,LinearMap.det_toMatrix,alternatingFormInner_apply,form_pullback_map]
  have hcomp : ((alternatingFormEquiv W k v).compContinuousLinearMap T).compContinuousLinearMap
      R.inverse = (alternatingFormEquiv W k v).compContinuousLinearMap (T.comp R.inverse) := rfl
  rw [hcomp,form_pullback_inner,real_inner_comm v]
  simp only [toLinearMap_comp,exteriorPower.map_comp,LinearMap.comp_apply]

end Dar.Forms
