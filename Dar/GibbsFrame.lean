module

public import Dar.GibbsAmbient

@[expose] public section

/-!
# Exterior energy in an orthonormal frame

Writing the operator as a scalar times a Gram operator yields a sum
of squares of evaluations on simple vectors, also in singular cases.
-/

open Set Metric MeasureTheory Filter Module TauCeti exteriorPower ConvexBody
open scoped RealInnerProductSpace Pointwise NNReal ContDiff

namespace Dar.Gibbs
open Competitor Boundary

noncomputable section

variable {n k : ℕ}

def tuple (i : powersetCard (Fin n) k) : Fin k → E n :=
  EuclideanSpace.basisFun (Fin n) ℝ ∘ powersetCard.ofFinEmbEquiv.symm i

theorem tuple_frame (i : powersetCard (Fin n) k) :
    ιMulti ℝ k (tuple i) = Wedge.frame (Fin n) k i := (Wedge.frame_eq i).symm

theorem tuple_unit (i : powersetCard (Fin n) k) : ‖ιMulti ℝ k (tuple i)‖ = 1 := by
  rw [tuple_frame,OrthonormalBasis.norm_eq_one]

theorem frame_norm_sq (v : Blade n k) :
    ‖v‖^2 = ∑ i : powersetCard (Fin n) k, ⟪v,ιMulti ℝ k (tuple i)⟫^2 := by
  simp_rw [tuple_frame,OrthonormalBasis.sum_sq_inner_left]

private theorem transpose_tuple (T Q : E n →ₗ[ℝ] E n)
    (hq : ∀ x y, ⟪T x,y⟫ = ⟪x,Q y⟫) (v : Blade n k) (w : Fin k → E n) :
    ⟪exteriorPower.map k T v,ιMulti ℝ k w⟫ = ⟪v,ιMulti ℝ k (Q ∘ w)⟫ := by
  have hv : v ∈ Submodule.span ℝ (Set.range (ιMulti ℝ k (M := E n))) := by simp [ιMulti_span]
  induction hv using Submodule.span_induction with
  | zero => simp
  | add x y _ _ a b => simp only [map_add,inner_add_left,a,b]
  | smul c x _ a => erw [map_smul,real_inner_smul_left,real_inner_smul_left,a]
  | mem x hx =>
    obtain ⟨u,rfl⟩ := hx
    simp only [map_apply_ιMulti,inner_ιMulti_ιMulti,Function.comp_apply,hq]

theorem frame_energy (A T Q : E n →ₗ[ℝ] E n) (a : ℝ)
    (ha : ∀ x y, ⟪A x,y⟫ = ⟪a • T x,T y⟫)
    (hq : ∀ x y, ⟪T x,y⟫ = ⟪x,Q y⟫) (v : Blade n k) :
    ⟪exteriorPower.map k A v,v⟫ =
      a^k * ∑ i : powersetCard (Fin n) k, ⟪v,ιMulti ℝ k (Q ∘ tuple i)⟫^2 := by
  rw [Wedge.congruence (A:=A) T (a • LinearMap.id) ha v v,
    Wedge.scale_map,exteriorPower.map_id,LinearMap.smul_apply,LinearMap.id_apply,
    real_inner_smul_left,real_inner_self_eq_norm_sq,frame_norm_sq]
  simp_rw [transpose_tuple T Q hq]

end
end Dar.Gibbs
