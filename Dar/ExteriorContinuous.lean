module

public import Dar.WedgeDiagonal
public import TauCeti.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# Continuous dependence of exterior powers on the operator

Evaluate the operator on the vectors of an exterior basis. Each value is
a continuous alternating product. Reconstructing the operator from this
finite family is a linear operation on a finite-dimensional space.
-/

open Set Module exteriorPower
open scoped RealInnerProductSpace
namespace Dar.Boundary

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem continuous_exteriorPower (k : ℕ) :
    Continuous (fun A : V →L[ℝ] V =>
      (exteriorPower.map k A.toLinearMap).toContinuousLinearMap) := by
  classical
  let b := Module.finBasis ℝ V
  let B := b.exteriorPower k
  let F := fun A : V →L[ℝ] V => exteriorPower.map k A.toLinearMap
  let J := ((B.constr (M' := ↥(⋀[ℝ]^k V)) ℝ).trans
    LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  have h : Continuous (fun A : V →L[ℝ] V => fun i => F A (B i)) := by
    refine continuous_pi fun i => ?_
    change Continuous (fun A : V →L[ℝ] V => exteriorPower.map k A.toLinearMap (b.exteriorPower k i))
    simp only [exteriorPower.coe_basis,ιMulti_family,map_apply_ιMulti]
    let f := AlternatingMap.toContinuousAlternatingMap (ιMulti ℝ k (M := V))
    let g := fun (A : V →L[ℝ] V) j => A (b (powersetCard.ofFinEmbEquiv.symm i j))
    have hg : Continuous g := continuous_pi fun _ => continuous_id.clm_apply continuous_const
    have hcomp := (map_continuous f).comp hg
    rw [show ⇑f = ⇑(ιMulti ℝ k (M := V)) from AlternatingMap.coe_toContinuousAlternatingMap _] at hcomp
    exact hcomp
  have he (A : V →L[ℝ] V) : J (fun i => F A (B i)) = (F A).toContinuousLinearMap := by
    change ((B.constr ℝ) (fun i => F A (B i))).toContinuousLinearMap = _
    rw [B.constr_self]
  exact (J.continuous.comp h).congr fun A => he A

end Dar.Boundary
