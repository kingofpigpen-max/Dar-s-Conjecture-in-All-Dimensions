module

public import Dar.FormTransition

@[expose] public section

/-!
# Regularity of the chart flux

Twice continuous differentiability of the defining function and the
form, and three derivatives of the support function, suffice. No
extension of the inverse metric to the zero level is used.
-/

open Module Filter TauCeti ContinuousLinearMap
open scoped RealInnerProductSpace Topology

namespace Dar.Forms

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n k : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ V)
  {x : V} {M : V → V →L[ℝ] V}

theorem det_regular (hM : ContDiffAt ℝ 1 M x) :
    ContDiffAt ℝ 1 (fun y => (components b (M y)).det) x := by
  have h : ContDiffAt ℝ 1 (fun y => M y ∘ b) x :=
    contDiffAt_pi.mpr fun i => hM.clm_apply contDiffAt_const
  have he : (fun y => (components b (M y)).det) = chartVolume b ∘ (fun y => M y ∘ b) := by
    funext y
    simp only [Function.comp_apply,chartVolume_pullback,chartVolume_eval,mul_one]
  rw [he]
  exact (chartVolume b).toContinuousMultilinearMap.contDiff.contDiffAt.comp x h

theorem pair_regular {φ ψ : V → Form V k} (hM : ContDiffAt ℝ 1 M x)
    (hi : (M x).IsInvertible) (hφ : ContDiffAt ℝ 1 φ x) (hψ : ContDiffAt ℝ 1 ψ x) :
    ContDiffAt ℝ 1 (fun y => weightedPair b (M y) (φ y) (ψ y)) x := by
  have hp := ((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := ℝ) (E := V) (F := V) (G := ℝ) (ι := Fin k) 1).contDiffAt.comp x
      (hM.clm_inverse hi)).clm_apply hφ
  let E := (alternatingFormEquiv V k).symm.toLinearMap.toContinuousLinearMap
  have hp' := E.contDiff.contDiffAt.comp x hp
  have hψ' := E.contDiff.contDiffAt.comp x hψ
  simp only [weightedPair,alternatingFormInner_apply]
  exact (det_regular b hM).mul (hp'.inner ℝ hψ')

theorem exterior_regular {φ : V → Form V k} (hφ : ContDiffAt ℝ 1 φ x) (v : V) :
    ContDiffAt ℝ 1 (fun y => exterior v (φ y)) x :=
  (exterior (k := k) v).toContinuousLinearMap.contDiff.contDiffAt.comp x hφ

theorem fluxVector_regular {α : V → Form V (k+1)} {D : V → V →ₗ[ℝ] Form V (k+1)}
    (hM : ContDiffAt ℝ 1 M x) (hi : (M x).IsInvertible) (hα : ContDiffAt ℝ 1 α x)
    (hD : ∀ v, ContDiffAt ℝ 1 (fun y => D y v) x) :
    ContDiffAt ℝ 1 (fun y => fluxVector b (M y) (α y) (D y)) x := by
  unfold fluxVector
  apply ContDiffAt.sum
  intro j _
  refine ContDiffAt.smul ?_ contDiffAt_const
  unfold weightedFlux
  apply ContDiffAt.sum
  intro i _
  exact (pair_regular b hM hi (exterior_regular (hD (b i)) (b j))
      (exterior_regular hα (b i))).sub
    (pair_regular b hM hi (exterior_regular hα (b j))
      (exterior_regular (hD (b i)) (b i)))

namespace Projective

variable {F H : V → ℝ} {α : V → Form V (k+1)}

theorem tensor_regular (hF : ContDiffAt ℝ 1 F x) (hx : F x ≠ 0)
    (hH : ContDiffAt ℝ 3 H x) : ContDiffAt ℝ 1 (tensor F H) x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ H)) x :=
    (hH.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  let T : (V →L[ℝ] ℝ) →L[ℝ] V :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact (contDiffAt_const (c := T)).clm_comp ((hF.inv hx).smul hd)

omit [FiniteDimensional ℝ V] in
theorem gamma_regular (hF : ContDiffAt ℝ 2 F x) (hx : F x ≠ 0) (w : V) :
    ContDiffAt ℝ 1 (fun a => gamma F a w) x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ F) x := hF.fderiv_right (by norm_num)
  have hf : ContDiffAt ℝ 1 F x := hF.of_le (by norm_num)
  have hr : ContDiffAt ℝ 1 (fun a => rate F a w) x :=
    (hd.clm_apply (contDiffAt_const (c := w))).div hf hx
  have hs := ((ContinuousLinearMap.smulRightL ℝ V V).flip w).contDiff.contDiffAt.comp x
    ((hf.inv hx).smul hd)
  exact (hr.smul (contDiffAt_const (c := ContinuousLinearMap.id ℝ V))|>.add hs).neg

omit [FiniteDimensional ℝ V] in
theorem covariant_regular (hF : ContDiffAt ℝ 2 F x) (hx : F x ≠ 0)
    (hα : ContDiffAt ℝ 2 α x) (w : V) :
    ContDiffAt ℝ 1 (fun y => covariantLinear F α y w) x := by
  have hl := (hα.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := w))
  have hr := ((action (k+1)).contDiff.contDiffAt.comp x
    (hα.of_le (m := 1) (by norm_num))).clm_apply (gamma_regular hF hx w)
  exact hl.sub hr

theorem chartFlux_regular (hF : ContDiffAt ℝ 2 F x) (hx : F x ≠ 0)
    (hH : ContDiffAt ℝ 3 H x) (hi : (tensor F H x).IsInvertible)
    (hα : ContDiffAt ℝ 2 α x) :
    ContDiffAt ℝ 1 (chartFlux b F H α) x := by
  have hM := tensor_regular (hF.of_le (by norm_num)) hx hH
  have hv := fluxVector_regular b (D := covariantLinear F α) hM hi
    (hα.of_le (by norm_num)) (covariant_regular hF hx hα)
  have hρ : ContDiffAt ℝ 1 (fun y => (density (n+1) F y)⁻¹) x := by
    simp only [density,inv_inv]
    exact (hF.of_le (by norm_num)).pow _
  exact hρ.smul ((chartVolume b).curryLeft.contDiff.contDiffAt.comp x hv)

end Projective

end

end Dar.Forms
