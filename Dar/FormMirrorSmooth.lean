module

public import Dar.FormMirrorBilinear
public import Dar.FormMirrorFrozen

@[expose] public section

/-!
# Regularity of the frozen terms
-/

open Module Metric Filter TauCeti Set MeasureTheory TopologicalSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

open Halfspace Vanishing

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] {o : Orientation ℝ W (Fin (n+1+1))}
  {u : sphere (0 : W) 1} {H Z F B : W → ℝ} {t p : ℝ} {e z : Plane n}

namespace Fitted

variable (A : Fitted o u F B t e) (θ : Plane n → ℝ)

omit [FiniteDimensional ℝ W] in
theorem tracePair_local (hz : z ∈ A.D.target) (a : Form (Plane n) k)
    (b : Plane n → Form (Plane n) (k+1)) :
    A.tracePair θ z a b = A.pair z a ((A.traceAt θ b z).compContinuousLinearMap
      (fderiv ℝ A.D.symm z)) := by
  rw [← A.formPair_apply,A.formPair_eq]
  have he (w : Form (Plane n) k) : pullCLM (A.D.forward z) k
      (w.compContinuousLinearMap (fderiv ℝ A.D.symm z)) = w := by
    ext v
    change w ((fderiv ℝ A.D.symm z) ∘ A.D.forward z ∘ v) = w v
    exact congrArg w (funext fun i => DFunLike.congr_fun (A.D.inverse_forward hz) (v i))
  rw [he]
  rfl

variable (hF : Defining F) (hB : Support B) (hs : SmoothAway F) (hb : SmoothAway B)
  (hθ : ∀ z ∈ A.D.target, ContDiffAt ℝ ∞ θ z)

omit [FiniteDimensional ℝ W] in
include hF hB in
theorem tensor_regular (hz : z ∈ A.D.target) :
    (F ∘ lift o u) (A.D.symm z) ≠ 0 ∧
    (tensor (F ∘ lift o u) (B ∘ lift o u) (A.D.symm z)).IsInvertible := by
  have hn : 0 < (F ∘ lift o u) (A.D.symm z) := by
    rw [Function.comp_apply,lift_homogeneous o u hF.homogeneous]
    exact mul_pos (radius_pos o u _) (A.positive _ (A.D.map_target hz))
  refine ⟨hn.ne',?_⟩
  let M := tensor (F ∘ lift o u) (B ∘ lift o u) (A.D.symm z)
  have hi : Function.Injective M := by
    intro v w he
    apply (hessian_invertible (lift_pos o u hB _)).injective
    exact (smul_right_injective _ (inv_ne_zero hn.ne')) (by
      simpa only [M,tensor_hessian,_root_.smul_apply] using he)
  exact ⟨(LinearEquiv.ofInjectiveEndo M.toLinearMap hi).toContinuousLinearEquiv,rfl⟩

omit [FiniteDimensional ℝ W] in
include hF hB hs hb hθ in
theorem frozenTrace_smooth (a : Form (Plane n) k) (b : Form (Plane n) (k+1))
    (hz : z ∈ A.D.target) :
    ContDiffAt ℝ ∞ (fun x => A.frozenTrace θ x a b) z := by
  have hm := A.matrix_smooth θ (A.D.map_target hz)
    (by rw [A.D.right_inv hz]; exact hθ z hz) (k+1)
  obtain ⟨hn,hi⟩ := A.tensor_regular hF hB hz
  have hh := metricTrace_smooth (basis n) (smooth_lift o u hs).contDiffAt hn
    (smooth_lift o u hb).contDiffAt hi (hm.clm_apply (contDiffAt_const (c := b)))
  have ht : ContDiffAt ℝ ∞ (fun x => A.traceAt θ (fun _ => b) x) z :=
    hh.comp z (A.D.inverse_smooth hz)
  have h := smooth_comp_form ht ((A.D.inverse_smooth hz).fderiv_right (m := ∞) (by simp))
  refine (A.pair_smooth hF hB hs hb (z := id) hz contDiffAt_id (contDiffAt_const (c := a)) h)
    |>.congr_of_eventuallyEq ?_
  filter_upwards [A.D.open_target.mem_nhds hz] with y hy
  exact A.tracePair_local θ hy a _

omit [FiniteDimensional ℝ W] in
include hF hB hs hb hθ in
theorem frozenD_smooth (a : Form (Plane n) k) (b : Form (Plane n) (k+1))
    (hz : z ∈ A.D.target) :
    ContDiffAt ℝ ∞ (fun x => A.frozenD θ x a b) z := by
  have h := ((hθ z hz).fderiv_right (m := ∞) (by simp)).smulRight (contDiffAt_const (c := a))
  let D : (Plane n →L[ℝ] Form (Plane n) k) →L[ℝ] Form (Plane n) (k+1) :=
    ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Plane n) ℝ
  have hc : ContDiff ℝ ∞ D := by
    exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Plane n →L[ℝ] Form (Plane n) k)
      (F := Form (Plane n) (k+1)) D
  simp only [frozenD,formPair_apply]
  exact A.pair_smooth hF hB hs hb (z := id) hz contDiffAt_id
    (hc.contDiffAt.comp z h) contDiffAt_const

end Fitted

end

end Dar.Forms.Projective.Pole
