module

public import Dar.ShearRetract
public import TauCeti.AlgebraicTopology.Singular.Sphere

@[expose] public section

/-!
# Vertical homology when the horizontal level is empty

The inverse shear identifies the target of the vertical retraction with
the unit sphere in the vertical subspace. Its top reduced homology is
nonzero, including the case of a one-dimensional vertical subspace.
-/

open Set Metric ConvexBody CategoryTheory
open scoped Pointwise RealInnerProductSpace

namespace Dar.Schwarz
open Competitor Vanishing ShearPath

variable {n : ℕ} {W : Submodule ℝ (E n)} {K C : ConvexBody (E n)} {a b β : ℝ}

theorem retract_vertical_of_empty (ℓ : Wᗮ)
    (hf : HasRoundFibers W K (fun x => a + ⟪ℓ,x⟫))
    (hc : HasRoundFibers W C (fun x => b + ⟪ℓ,x⟫)) (hη : 0 < a - β*b)
    (he : level K C β ∩ horizontal W = ∅) :
    Deforms (vertical_subset ℓ hf hc hη) := by
  apply retract_vertical_of_nonpos ℓ hf hc hη
  intro x
  by_cases hx : x.val = 0
  · simp [hx,difference]
  have hp := inv_pos.mpr (norm_pos_iff.mpr hx)
  let u : U n := ⟨NormedSpace.normalize x.val,
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hx)⟩
  have hm : u ∈ horizontal W := Wᗮ.smul_mem ‖x.val‖⁻¹ x.property
  have hn : u ∉ level K C β := fun hu =>
    notMem_empty u (he.subset ⟨hu,hm⟩)
  change ¬ β * C.innerSupportFun (‖x.val‖⁻¹ • x.val) < K.innerSupportFun (‖x.val‖⁻¹ • x.val) at hn
  rw [not_lt,innerSupportFun_smul_of_nonneg _ _ hp.le,innerSupportFun_smul_of_nonneg _ _ hp.le,
    mul_left_comm,mul_le_mul_iff_right₀ hp] at hn
  exact sub_nonpos.mpr hn

theorem vertical_nontrivial (ℓ : Wᗮ) (hd : 0 < Module.finrank ℝ W) :
    Nontrivial ((singular (U n)).group (Module.finrank ℝ W - 1) (verticalTarget ℓ)) := by
  let k := Module.finrank ℝ W - 1
  let b : OrthonormalBasis (Fin (k+1)) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex (finCongr (by unfold k; omega))
  let e := (singularFunctor k).mapIso (TopCat.isoOfHomeo
    (X := TopCat.of ↥(verticalTarget ℓ)) (Y := TopCat.of ↥(sphere (0 : W) 1))
    (verticalHomeomorph ℓ))
  let f := TauCeti.reducedSingularHomologySphereIso (ModuleCat.of ℝ ℝ) b
  let g := (e ≪≫ f).toLinearEquiv
  exact ⟨g.symm 0,g.symm 1,g.symm.injective.ne zero_ne_one⟩

end Dar.Schwarz
