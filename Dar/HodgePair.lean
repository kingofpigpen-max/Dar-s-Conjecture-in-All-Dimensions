module

public import Dar.PrekopaExterior
public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

@[expose] public section

/-!
# Complementary forms and the volume pairing

In a fixed orthonormal basis the Hodge map is signed
complementation. Its defining inner product is the pairing
obtained by wedging to top degree.
-/

open Set Module exteriorPower
open scoped RealInnerProductSpace

namespace Dar.Hodge

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {k l : ℕ} (h : k+l = finrank ℝ F)

abbrev Index (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] :=
  Fin (finrank ℝ F)

noncomputable abbrev basis (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] := stdOrthonormalBasis ℝ F

noncomputable def orientation (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] : ↥(⋀[ℝ]^(finrank ℝ F) F) ≃ₗ[ℝ] ℝ :=
  let f := LinearEquiv.ofFinrankEq (R:=ℝ) (↥(⋀[ℝ]^(finrank ℝ F) F)) ℝ
    (by simp [exteriorPower.finrank_eq])
  let a := (isUnit_apply_topVector f (basis F).toBasis).unit
  f.trans (.smulOfUnit a⁻¹)

private theorem orientation_apply : orientation F (basis F).toBasis.topVector = 1 := by
  unfold orientation
  let f := LinearEquiv.ofFinrankEq (R:=ℝ) (↥(⋀[ℝ]^(finrank ℝ F) F)) ℝ
    (by simp [exteriorPower.finrank_eq])
  exact Units.inv_mul (isUnit_apply_topVector f (basis F).toBasis).unit

noncomputable def complement (h : k+l = finrank ℝ F) :
    powersetCard (Index F) l ≃ powersetCard (Index F) k :=
  powersetCard.compl (by simpa [Index] using h)

noncomputable def dual (h : k+l = finrank ℝ F) : ↥(⋀[ℝ]^k F) ≃ₗ[ℝ] ↥(⋀[ℝ]^l F) :=
  ((basis F).exteriorPower k).toBasis.equiv
    ((((basis F).exteriorPower l).toBasis.reindex (complement h)).groupSMul powersetCard.sign)
    (Equiv.refl _)

private theorem dual_apply (I : powersetCard (Index F) k) :
    dual h (((basis F).exteriorPower k) I) =
      powersetCard.sign I • ((basis F).exteriorPower l) ((complement h).symm I) := by
  change dual h (((basis F).exteriorPower k).toBasis I) = _
  rw [dual,Basis.equiv_apply,Basis.groupSMul_apply]
  simp only [Equiv.refl_apply,Pi.smul_apply',Basis.reindex_apply,OrthonormalBasis.coe_toBasis]

theorem dual_inner (x y : ⋀[ℝ]^k F) : ⟪dual h x,dual h y⟫ = ⟪x,y⟫ := by
  have he : (innerₗ _).compl₁₂ (dual h).toLinearMap (dual h).toLinearMap = innerₗ _ := by
    refine ((basis F).exteriorPower k).toBasis.ext fun I =>
      ((basis F).exteriorPower k).toBasis.ext fun J => ?_
    simp only [LinearMap.compl₁₂_apply,LinearEquiv.coe_coe,innerₗ_apply_apply,
      OrthonormalBasis.coe_toBasis,dual_apply]
    by_cases hij : I = J
    · subst J
      rcases Int.units_eq_one_or (powersetCard.sign I) with hi | hi <;> simp [hi]
    · have hne := (complement h).symm.injective.ne hij
      rcases Int.units_eq_one_or (powersetCard.sign I) with hi | hi <;>
        rcases Int.units_eq_one_or (powersetCard.sign J) with hj | hj <;>
          simp [hi,hj,OrthonormalBasis.inner_eq_zero _ hne,OrthonormalBasis.inner_eq_zero _ hij]
  exact DFunLike.congr_fun (DFunLike.congr_fun he x) y

theorem dual_pair (x : ⋀[ℝ]^k F) (y : ⋀[ℝ]^l F) :
    ⟪dual h x,y⟫ = wedgePairing (orientation F) h x y := by
  have he : (innerₗ _).comp (dual h).toLinearMap = wedgePairing (orientation F) h := by
    rw [wedgePairing_eq_apply_topVector_smul _ _ (basis F).toBasis,orientation_apply,one_smul]
    refine ((basis F).exteriorPower k).toBasis.ext fun I =>
      ((basis F).exteriorPower l).toBasis.ext fun J => ?_
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,innerₗ_apply_apply,
      LinearEquiv.trans_apply,← OrthonormalBasis.toBasis_exteriorPower,Basis.repr_self,
      Basis.repr_symm_single,one_smul,Basis.groupSMul_apply,Pi.smul_apply',Basis.reindex_apply]
    rw [show ((basis F).exteriorPower k).toBasis I = ((basis F).exteriorPower k) I by simp only [OrthonormalBasis.coe_toBasis],
      dual_apply]
    have hu : ⟪((basis F).exteriorPower l) ((complement h).symm I),
        ((basis F).exteriorPower l).toBasis J⟫ =
        ((basis F).exteriorPower l).toBasis.dualBasis ((complement h).symm I)
          (((basis F).exteriorPower l).toBasis J) := by
      rw [Basis.dualBasis_apply_self]
      simp only [OrthonormalBasis.coe_toBasis,OrthonormalBasis.inner_eq_ite,eq_comm (a := J)]
    rcases Int.units_eq_one_or (powersetCard.sign I) with hi | hi
    · rw [hi,one_smul,one_smul]
      exact hu
    · rw [hi]
      simpa [complement] using congrArg Neg.neg hu
  exact DFunLike.congr_fun (DFunLike.congr_fun he x) y

end Dar.Hodge
