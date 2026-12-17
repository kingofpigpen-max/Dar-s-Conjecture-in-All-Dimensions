module

public import Dar.FormFlatBoundary
public import Dar.FormGreenSphere

@[expose] public section

/-!
# Flattening the positive levels of smooth support functions

The transverse field is the negative Hessian gradient of the
defining function. In the resulting coordinates reflection gives
both absolute conditions for the restored smooth form.
-/

open Module Metric Filter TauCeti Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective

open Halfspace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {H f : V → ℝ} {x : V}

theorem hessian_smooth (hH : ContDiffAt ℝ ∞ H x) : ContDiffAt ℝ ∞ (hessian H) x := by
  let T : (V →L[ℝ] ℝ) →L[ℝ] V :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ H)) x :=
    (hH.fderiv_right (m := ∞) (by simp)).fderiv_right (by simp)
  have he (z : V) : hessian H z = T.comp (fderiv ℝ (fderiv ℝ H) z) := by
    ext v
    apply ext_inner_right ℝ
    intro w
    rw [hessian_inner,ContinuousLinearMap.comp_apply]
    exact InnerProductSpace.toDual_symm_apply.symm
  rw [show hessian H = _ from funext he]
  exact (contDiffAt_const (c := T)).clm_comp hd

theorem levelNormal_smooth (hH : ContDiffAt ℝ ∞ H x) (hf : ContDiffAt ℝ ∞ f x)
    (hp : ∀ v : V, v ≠ 0 → 0 < ⟪hessian H x v,v⟫) :
    ContDiffAt ℝ ∞ (levelNormal H f) x := by
  let T : (V →L[ℝ] ℝ) →L[ℝ] V :=
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hf.fderiv_right (by simp)
  exact (((hessian_smooth hH).clm_inverse (hessian_invertible hp)).clm_apply
    (T.contDiff.contDiffAt.comp x hd)).neg

namespace Pole

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] (o : Orientation ℝ W (Fin (n+1+1)))
  {F B : W → ℝ} {t : ℝ} (u : sphere (0 : W) 1) {e y : Plane n}

def SmoothAway (B : W → ℝ) : Prop := ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ B x

theorem smooth_lift (hB : SmoothAway B) : ContDiff ℝ ∞ (B ∘ lift o u) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (hB _ (lift_ne o u x)).comp x (lift_smooth o u).contDiffAt

theorem smooth_parameter (hF : Defining F) (hs : SmoothAway F) :
    ContDiff ℝ ∞ (onSphere F ∘ ψ o u) := by
  have he : onSphere F ∘ ψ o u = (radius o u)⁻¹ * (F ∘ lift o u) := by
    funext x
    rw [Pi.mul_apply,Pi.inv_apply,Function.comp_apply,Function.comp_apply,
      lift_homogeneous o u hF.homogeneous,inv_mul_cancel_left₀ (radius_pos o u x).ne']
  rw [he]
  exact ((radius_smooth o u).inv (fun z => (radius_pos o u z).ne')).mul (smooth_lift o u hs)

abbrev LevelChart (F B : W → ℝ) (t : ℝ) (e : Plane n) :=
  FlatChart e (fun z => onSphere F (ψ o u z) - t)
    (levelNormal (B ∘ lift o u) (onSphere F ∘ ψ o u))

theorem levelChart_exists (he : ‖e‖ = 1)
    (hF : Defining F) (hB : Support B) (hs : SmoothAway F) (hb : SmoothAway B)
    (hx : onSphere F (ψ o u y) = t) (hr : fderiv ℝ (onSphere F ∘ ψ o u) y ≠ 0)
    {U : Set (Plane n)} (hu : U ∈ 𝓝 y) :
    ∃ D : LevelChart o u F B t e, y ∈ D.source ∧ D.source ⊆ U := by
  have hd := smooth_parameter o u hF hs
  have hn := smooth_lift o u hb
  refine flat_chart he (sub_eq_zero.mpr hx) (Eventually.of_forall fun z =>
      hd.contDiffAt.sub contDiffAt_const) (Eventually.of_forall fun z =>
        levelNormal_smooth hn.contDiffAt hd.contDiffAt (lift_pos o u hB z)) ?_ hu
  rw [fderiv_sub_const]
  exact (levelNormal_negative (lift_pos o u hB y) hr).ne

theorem levelChart_absolute (D : LevelChart o u F B t e) (hy : y ∈ D.source)
    (hx : onSphere F (ψ o u y) = t)
    {α : Plane n → Form (Plane n) (k+1)} (hα : ContDiff ℝ ∞ α) :
    let β := D.restore (averageForm e α)
    let N := levelNormal (B ∘ lift o u) (onSphere F ∘ ψ o u) y
    (β y).curryLeft N = 0 ∧ (extDeriv β y).curryLeft N = 0 :=
  D.absolute (average_smooth hα) (average_invariant e α) hy (sub_eq_zero.mpr hx)

end Pole

end

end Dar.Forms.Projective
