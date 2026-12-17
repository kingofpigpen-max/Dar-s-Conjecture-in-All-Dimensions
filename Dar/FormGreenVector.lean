module

public import Dar.FormFluxRegularity
public import Dar.FormChartEstimate

@[expose] public section

/-!
# Boundary term for the weighted adjoint

Insert the vector representing the weighted pairing with exterior
multiplication into the first slot of the coordinate volume form.
The resulting form transforms by the determinant times the usual
pullback. This also identifies its normal component with contraction
of the higher-degree form by the metric normal.
-/

open TauCeti Module ContinuousLinearMap
open scoped RealInnerProductSpace

namespace Dar.Forms

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {n k : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ V)
  (M : V →L[ℝ] V) (β : Form V k) (α : Form V (k+1)) {A : V →L[ℝ] V}

theorem weighted_exterior_adjoint (v : V) :
    weightedPair b M (exterior v β) α = weightedPair b M β
      (α.curryLeft (adjoint M.inverse v)) := by
  rw [weightedPair,exterior_pullback,exterior_adjoint,weightedPair]

def greenVector : V := ∑ i, weightedPair b M (exterior (b i) β) α • b i

theorem green_inner (v : V) :
    weightedPair b M (exterior v β) α = ⟪v,greenVector b M β α⟫ := by
  rw [weighted_exterior_adjoint,greenVector,inner_sum]
  simp only [real_inner_smul_right,weighted_exterior_adjoint]
  unfold weightedPair
  conv_lhs => rw [← b.sum_repr' v]
  simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]; ring

theorem green_change (ha : A.IsInvertible) (i : Fin (n+1)) :
    weightedPair b ((adjoint A).comp (M.comp A))
      (exterior (b i) (β.compContinuousLinearMap A)) (α.compContinuousLinearMap A) =
      (components b A).det ^ 2 * ⟪b i,A.inverse (greenVector b M β α)⟫ := by
  have he : exterior (b i) (β.compContinuousLinearMap A) =
      (exterior (adjoint A.inverse (b i)) β).compContinuousLinearMap A := by
    rw [exterior_pullback,← ContinuousLinearMap.comp_apply,← adjoint_comp,ha.inverse_comp_self,
      adjoint_id,ContinuousLinearMap.id_apply]
  rw [he,weightedPair_pullback b ha,green_inner,adjoint_inner_left]

theorem greenVector_pull (ha : A.IsInvertible) :
    greenVector b ((adjoint A).comp (M.comp A))
      (β.compContinuousLinearMap A) (α.compContinuousLinearMap A) =
      (components b A).det ^ 2 • A.inverse (greenVector b M β α) := by
  conv_lhs =>
    unfold greenVector
    simp only [green_change b M β α ha,mul_smul,← Finset.smul_sum]
  rw [b.sum_repr']

def greenForm (ρ : ℝ) : Form V n :=
  ρ⁻¹ • (chartVolume b).curryLeft (greenVector b M β α)

theorem greenForm_pull (ha : A.IsInvertible) (ρ : ℝ) :
    greenForm b ((adjoint A).comp (M.comp A))
      (β.compContinuousLinearMap A) (α.compContinuousLinearMap A) ρ =
      (components b A).det • (greenForm b M β α ρ).compContinuousLinearMap A := by
  rw [greenForm,greenVector_pull b M β α ha,map_smul,greenForm]
  ext z
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.curryLeft_apply_apply,
    smul_eq_mul]
  have he : Matrix.vecCons (greenVector b M β α) (A ∘ z) =
      A ∘ Matrix.vecCons (A.inverse (greenVector b M β α)) z := by
    funext j
    cases j using Fin.cases <;> simp [ha.self_apply_inverse]
  rw [he,chartVolume_pullback]
  ring

theorem greenForm_change {ρ : ℝ} (hρ : ρ ≠ 0) (ha : A.IsInvertible) (i : Fin (n+1)) :
    ρ * (components b A).det * ((-1 : ℝ) ^ i.val *
      ((greenForm b M β α ρ).compContinuousLinearMap A) (i.removeNth b)) =
    weightedPair b ((adjoint A).comp (M.comp A))
      (exterior (b i) (β.compContinuousLinearMap A)) (α.compContinuousLinearMap A) := by
  rw [green_change b M β α ha]
  change ρ * (components b A).det * ((-1 : ℝ)^i.val * (ρ⁻¹ *
    (((chartVolume b).curryLeft (greenVector b M β α)).compContinuousLinearMap A)
      (i.removeNth b))) = _
  have h := chartVolume_insert_pullback b ha (greenVector b M β α) i
  calc
    _ = (components b A).det * ((-1 : ℝ)^i.val *
        (((chartVolume b).curryLeft (greenVector b M β α)).compContinuousLinearMap A)
          (i.removeNth b)) := by field_simp
    _ = _ := by rw [h]; ring

end

end Dar.Forms
