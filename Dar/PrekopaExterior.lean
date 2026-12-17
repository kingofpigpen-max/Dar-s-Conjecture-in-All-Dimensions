module

public import Dar.Prekopa
public import Dar.WedgeOrder
public import Dar.ExteriorContinuous

@[expose] public section

/-!
# The exterior representation

The operator on an exterior power depends smoothly on the original
endomorphism. Its matrix coefficients are inner products of two
alternating products. In particular, a Gram matrix of linear maps
remains a Gram matrix on applying the representation.
-/

open Set Module exteriorPower
open scoped RealInnerProductSpace

namespace Dar.Prekopa
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ W] {A : Operator V} {k : ℕ}

noncomputable def wedge (k : ℕ) (A : Operator V) : Operator (↥(⋀[ℝ]^k V)) :=
  (exteriorPower.map k A.toLinearMap).toContinuousLinearMap

private theorem smooth_linear {M N : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N] (L : M →L[ℝ] N) : ContDiff ℝ 2 L :=
  L.contDiff

theorem wedge_smooth (k : ℕ) : ContDiff ℝ 2 (wedge (V := V) k) := by
  classical
  let b := Module.finBasis ℝ V
  let B := b.exteriorPower k
  let F := fun A : Operator V => exteriorPower.map k A.toLinearMap
  let J := ((B.constr (M' := ↥(⋀[ℝ]^k V)) ℝ).trans
    LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  have h : ContDiff ℝ 2 (fun A : Operator V => fun i => F A (B i)) := by
    refine contDiff_pi.mpr fun i => ?_
    change ContDiff ℝ 2 (fun A : Operator V => exteriorPower.map k A.toLinearMap (b.exteriorPower k i))
    simp only [exteriorPower.coe_basis,ιMulti_family,map_apply_ιMulti]
    let f := AlternatingMap.toContinuousAlternatingMap (ιMulti ℝ k (M := V))
    let g := fun (A : Operator V) j => A (b (powersetCard.ofFinEmbEquiv.symm i j))
    have hg : ContDiff ℝ 2 g := contDiff_pi.mpr fun _ => contDiff_id.clm_apply contDiff_const
    have hc : ContDiff ℝ 2 (f ∘ g) := f.toContinuousMultilinearMap.contDiff.comp hg
    rw [show ⇑f = ⇑(ιMulti ℝ k (M := V)) from AlternatingMap.coe_toContinuousAlternatingMap _] at hc
    exact hc
  have he (A : Operator V) : J (fun i => F A (B i)) = wedge k A := by
    change ((B.constr ℝ) (fun i => F A (B i))).toContinuousLinearMap = _
    rw [B.constr_self]
    rfl
  rw [← funext he]
  have hj := smooth_linear (M := powersetCard (Fin (finrank ℝ V)) k → ↥(⋀[ℝ]^k V))
    (N := Operator (↥(⋀[ℝ]^k V))) J.toContinuousLinearMap
  exact hj.comp h

theorem wedge_mul (k : ℕ) (A B : Operator V) : wedge k (A * B) = wedge k A * wedge k B := by
  apply ContinuousLinearMap.ext
  intro x
  change exteriorPower.map k (A.toLinearMap ∘ₗ B.toLinearMap) x = _
  rw [exteriorPower.map_comp]
  rfl

theorem wedge_gram (T S : V →ₗ[ℝ] W) (h : ∀ x y, ⟪A x,y⟫ = ⟪T x,S y⟫)
    (x y : ⋀[ℝ]^k V) : ⟪wedge k A x,y⟫ =
      ⟪exteriorPower.map k T x,exteriorPower.map k S y⟫ := by
  have hx : x ∈ Submodule.span ℝ (Set.range (ιMulti ℝ k (M := V))) := by simp [ιMulti_span]
  have hy : y ∈ Submodule.span ℝ (Set.range (ιMulti ℝ k (M := V))) := by simp [ιMulti_span]
  change ⟪exteriorPower.map k A.toLinearMap x,y⟫ = _
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x z _ _ a b => simp only [map_add,inner_add_left,a,b]
  | smul c x _ a => simp only [map_smul,real_inner_smul_left,a]
  | mem x hx =>
    obtain ⟨u,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => simp
    | add y z _ _ a b => simp only [map_add,inner_add_right,a,b]
    | smul c y _ a => simp only [map_smul,real_inner_smul_right,a]
    | mem y hy =>
      obtain ⟨v,rfl⟩ := hy
      simp only [map_apply_ιMulti,inner_ιMulti_ιMulti,Function.comp_apply,
        ContinuousLinearMap.coe_coe,h]

theorem factor (ha : A.IsPositive) :
    ∃ S : V →ₗ[ℝ] V, ∀ x y, ⟪A x,y⟫ = ⟪S x,S y⟫ := by
  let S := PowerGap.root ha.toLinearMap
  have he (x) : ⟪A x,x⟫ = ⟪S x,S x⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact (PowerGap.project_norm ha.toLinearMap x).symm
  exact ⟨S,Wedge.polarized S LinearMap.id ha.isSymmetric LinearMap.IsSymmetric.id he⟩

theorem wedge_pos (ha : A.IsPositive) (k : ℕ) : (wedge k A).IsPositive :=
  (LinearMap.isPositive_toContinuousLinearMap_iff _).mpr (Wedge.positive ha.toLinearMap k)

theorem wedge_definite (ha : A.IsPositive) (hd : Definite A) (k : ℕ) :
    Definite (wedge k A) := by
  obtain ⟨S,hS⟩ := factor ha
  have hi : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    by_contra h
    have hh := hd _ h
    simp [hS,hx] at hh
  intro x hx
  have hm : Function.Injective (exteriorPower.map k S) :=
    exteriorPower.map_injective_field hi
  rw [wedge_gram S S hS,real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr (fun h => hx (hm (h.trans (map_zero _).symm))))

end Dar.Prekopa
