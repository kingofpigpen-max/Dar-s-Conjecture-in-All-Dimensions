module

public import Dar.PrekopaGram
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

/-!
# The block inequality for an exterior representation

After contraction against a family of vectors, the multiplicative
identity contributes exactly the energy of the contracted first
derivative. The remaining Gram term is nonnegative.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Dar.Prekopa

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem symmetric_deriv {f : ℝ → Operator V} {B : Operator V} {t : ℝ}
    (hd : HasDerivAt f B t) (hs : ∀ᶠ s in 𝓝 t, (f s).toLinearMap.IsSymmetric) :
    B.toLinearMap.IsSymmetric := by
  intro x y
  have hm (v w : V) : HasDerivAt (fun s => ⟪f s v,w⟫) ⟪B v,w⟫ t := by
    simpa using (hd.clm_apply (hasDerivAt_const _ v)).inner ℝ (hasDerivAt_const _ w)
  change ⟪B x,y⟫ = ⟪x,B y⟫
  rw [real_inner_comm (B y)]
  exact (hm x y).unique ((hm y x).congr_of_eventuallyEq
    (hs.mono fun _ h => (h x y).trans (real_inner_comm _ _)))

variable [FiniteDimensional ℝ V] {A D E : Operator V} (k : ℕ)

omit [FiniteDimensional ℝ V] in
private theorem symmetric_line (ha : A.toLinearMap.IsSymmetric) (hd : D.toLinearMap.IsSymmetric)
    (t : ℝ) : (A + t • D).toLinearMap.IsSymmetric :=
  ha.add (hd.smul (c := t) (by simp))

private theorem first_symm (ha : A.toLinearMap.IsSymmetric) (hd : D.toLinearMap.IsSymmetric) :
    (fderiv ℝ (wedge k) A D).toLinearMap.IsSymmetric :=
  symmetric_deriv (deriv_line ((wedge_smooth k).differentiable (by norm_num)) A D)
    (Eventually.of_forall fun t => Wedge.symmetric (symmetric_line ha hd t) k)

private theorem second_symm (ha : A.toLinearMap.IsSymmetric) (hd : D.toLinearMap.IsSymmetric)
    (he : E.toLinearMap.IsSymmetric) :
    (fderiv ℝ (fderiv ℝ (wedge k)) A D E).toLinearMap.IsSymmetric := by
  have hh : ContDiff ℝ 1 (fderiv ℝ (wedge (V := V) k)) :=
    (wedge_smooth k).fderiv_right (by norm_num)
  exact symmetric_deriv (deriv2_line (hh.differentiable (by norm_num)) A D E)
    (Eventually.of_forall fun t => first_symm k (symmetric_line ha hd t) he)

theorem wedge_one : wedge (V := V) k 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  change exteriorPower.map k (LinearMap.id (R := ℝ) (M := V)) x = _
  rw [exteriorPower.map_id]
  rfl

private theorem energy {m : ℕ} (ha : IsUnit A)
    (D : Fin m → Operator V) (v : Fin m → ↥(⋀[ℝ]^k V)) (z : ↥(⋀[ℝ]^k V))
    (hz : wedge k A z = ∑ i, fderiv ℝ (wedge k) A (D i) (v i)) (i : Fin m) :
    (∑ j, ⟪(fderiv ℝ (wedge k) A (D i) * wedge k (Ring.inverse A) *
      fderiv ℝ (wedge k) A (D j)) (v j),v i⟫) = ⟪fderiv ℝ (wedge k) A (D i) z,v i⟫ := by
  simp only [mul_apply_eq_comp,← sum_inner,← map_sum,← hz]
  have he : wedge k (Ring.inverse A) (wedge k A z) = z := by
    rw [← mul_apply_eq_comp,← wedge_mul,Ring.inverse_mul_cancel _ ha,wedge_one,one_apply_eq_self]
  rw [he]

theorem wedge_nakano (ha : A.IsPositive) (hp : Definite A) {X : Type*}
    (B : X → Operator V) (hs : ∀ d, (B d).toLinearMap.IsSymmetric) :
    Nakano (wedge k A) (fun d => fderiv ℝ (wedge k) A (B d))
      (fun d e => fderiv ℝ (fderiv ℝ (wedge k)) A (B d) (B e)) := by
  refine ⟨wedge_pos ha _,wedge_definite ha hp _,fun _ => first_symm _ ha.isSymmetric (hs _),?_,?_⟩
  · intro d e x y
    have hm := (wedge_smooth (V := V) k).contDiffAt (x := A)
    have hh := hm.isSymmSndFDerivAt (by simp)
    rw [hh (B d) (B e)]
    exact (second_symm k ha.isSymmetric (hs e) (hs d) x y).trans (real_inner_comm _ _)
  · intro m d v z hz
    let L (i) := B (d i)
    have he := derivative_gram ha hp L (fun i => hs _) v
    refine le_trans (le_add_of_nonneg_right he) (le_of_eq ?_)
    rw [← Finset.sum_add_distrib]
    have he' (i) : ⟪fderiv ℝ (wedge k) A (L i) z,v i⟫ =
        ⟪fderiv ℝ (wedge k) A (L i) (v i),z⟫ :=
      (first_symm k ha.isSymmetric (hs (d i)) z (v i)).trans (real_inner_comm _ _)
    calc
      _ = ∑ i, ⟪fderiv ℝ (wedge k) A (L i) z,v i⟫ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← energy k hp.isUnit L v z hz i,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [← curvature_wedge k hp.isUnit,add_apply,inner_add_left]
      _ = _ := by simp_rw [he',← sum_inner]; exact congrArg (fun y => ⟪y,z⟫) hz.symm

end Dar.Prekopa
