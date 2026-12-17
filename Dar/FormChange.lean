module

public import Dar.FormPullback

@[expose] public section

/-!
# Change of frame for the flux

The covector slot in the contraction transforms contragrediently to
the slot of the covariant derivative. The two frame changes thus
cancel. The free slot transforms as a vector, with an additional
factor of the determinant squared from the weighted pairing.
-/

open Module TauCeti ContinuousLinearMap

open scoped RealInnerProductSpace

namespace Dar.Forms

noncomputable section

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {k : ℕ} [Fintype ι] [DecidableEq ι]
  (b : OrthonormalBasis ι ℝ V)

private def wedgeBy (α : Form V k) : V →ₗ[ℝ] Form V (k+1) :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℝ).toLinearMap.comp
    (((ContinuousLinearMap.smulRightL ℝ V (Form V k)).flip α).toLinearMap.comp
      (innerSL ℝ (E := V)).toLinearMap)

private theorem wedgeBy_apply (α : Form V k) (v : V) : wedgeBy α v = exterior v α := by
  rw [exterior_uncurry]
  rfl

private def pairMap (M : V →L[ℝ] V) (k : ℕ) : Form V k →ₗ[ℝ] Form V k →ₗ[ℝ] ℝ :=
  (components b M).det • (LinearMap.comp (alternatingFormInner V k)
    (ContinuousAlternatingMap.compContinuousLinearMapCLM M.inverse).toLinearMap)

private theorem pairMap_apply (M : V →L[ℝ] V) (α β : Form V k) :
    pairMap b M k α β = weightedPair b M α β := rfl

variable (M : V →L[ℝ] V) (α : Form V (k+1))

private def term (u : V) (d : Form V (k+1)) (w : V) : ℝ :=
  weightedPair b M (exterior u d) (exterior w α) -
  weightedPair b M (exterior u α) (exterior w d)

private def termU (d : Form V (k+1)) (w : V) : V →ₗ[ℝ] ℝ :=
  (((pairMap b M _).flip (exterior w α)).comp (wedgeBy d)) -
  (((pairMap b M _).flip (exterior w d)).comp (wedgeBy α))

private def termD (u w : V) : Form V (k+1) →ₗ[ℝ] ℝ :=
  (((pairMap b M _).flip (exterior w α)).comp (exterior u)) -
  ((pairMap b M _ (exterior u α)).comp (exterior w))

private def termW (u : V) (d : Form V (k+1)) : V →ₗ[ℝ] ℝ :=
  ((pairMap b M _ (exterior u d)).comp (wedgeBy α)) -
  ((pairMap b M _ (exterior u α)).comp (wedgeBy d))

private theorem termU_apply (u w : V) (d : Form V (k+1)) :
    termU b M α d w u = term b M α u d w := by
  simp only [termU,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.flip_apply,
    wedgeBy_apply,pairMap_apply,term]

private theorem termW_apply (u w : V) (d : Form V (k+1)) :
    termW b M α u d w = term b M α u d w := by
  simp only [termW,LinearMap.sub_apply,LinearMap.comp_apply,wedgeBy_apply,pairMap_apply,term]

private theorem termD_apply (u w : V) (d : Form V (k+1)) :
    termD b M α u w d = term b M α u d w := rfl

variable (D : V →ₗ[ℝ] Form V (k+1))

def fluxVector : V := ∑ i, weightedFlux b M α (fun j => D (b j)) i • b i

private theorem term_sum (u : V) :
    ∑ i, term b M α u (D (b i)) (b i) = ⟪u,fluxVector b M α D⟫ := by
  have he (d : Form V (k+1)) (w : V) :
      term b M α u d w = ∑ j, ⟪b j,u⟫ * term b M α (b j) d w := by
    simpa only [map_sum,map_smul,smul_eq_mul,termU_apply] using
      congrArg (termU b M α d w) (b.sum_repr' u).symm
  simp_rw [he]
  rw [Finset.sum_comm]
  simp only [fluxVector,weightedFlux,inner_sum,real_inner_smul_right,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [real_inner_comm]; unfold term; ring

private theorem term_trace {A : V →L[ℝ] V} (ha : A.IsInvertible) (u : V) :
    ∑ i, term b M α u (D (A (b i))) (adjoint A.inverse (b i)) =
      ⟪u,fluxVector b M α D⟫ := by
  have he (i : ι) :
      term b M α u (D (A (b i))) (adjoint A.inverse (b i)) =
      ∑ j, ⟪b i,A.inverse (b j)⟫ * term b M α u (D (A (b i))) (b j) := by
    simpa only [map_sum,map_smul,smul_eq_mul,termW_apply,adjoint_inner_right,
      real_inner_comm (A.inverse _) (b i)] using
      congrArg (termW b M α u (D (A (b i)))) (b.sum_repr' (adjoint A.inverse (b i))).symm
  simp_rw [he]
  rw [Finset.sum_comm,← term_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h : ∑ i, ⟪b i,A.inverse (b j)⟫ • D (A (b i)) = D (b j) := by
    simpa only [map_sum,map_smul,ha.self_apply_inverse] using
      congrArg (fun w => D (A w)) (b.sum_repr' (A.inverse (b j)))
  simpa only [map_sum,map_smul,smul_eq_mul,termD_apply] using
    congrArg (termD b M α u (b j)) h

theorem weightedFlux_change {A : V →L[ℝ] V} (ha : A.IsInvertible) (j : ι) :
    weightedFlux b ((adjoint A).comp (M.comp A)) (α.compContinuousLinearMap A)
      (fun i => (D (A (b i))).compContinuousLinearMap A) j =
      (components b A).det ^ 2 * ⟪b j,A.inverse (fluxVector b M α D)⟫ := by
  have he (u : V) (a : Form V (k+1)) :
      exterior u (a.compContinuousLinearMap A) =
      (exterior (adjoint A.inverse u) a).compContinuousLinearMap A := by
    rw [exterior_pullback,← ContinuousLinearMap.comp_apply,← adjoint_comp,ha.inverse_comp_self,
      adjoint_id,ContinuousLinearMap.id_apply]
  rw [← adjoint_inner_left,← term_trace b M α D ha,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold term
  simp only [he,weightedPair_pullback b ha,mul_sub]

end

end Dar.Forms
