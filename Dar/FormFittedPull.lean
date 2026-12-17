module

public import Dar.FormFittedChart

@[expose] public section

/-!
# Inserting smooth fields in a chart

Extension by zero is a right inverse to pulling the form back to
the straightened chart. Its image satisfies both absolute conditions
if the input has reflection symmetry in every boundary chart.
-/

open Module Metric Filter TauCeti Set
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms

open Halfspace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {e z : E} {k : ℕ} {f : E → ℝ} {N : E → E}

theorem Halfspace.FlatChart.read_insert (D : FlatChart e f N)
    (α : E → Form E k) (hz : z ∈ D.target) :
    (D.insertForm α (D.symm z)).compContinuousLinearMap (fderiv ℝ D.symm z) = α z := by
  let g := D.toOpenPartialHomeomorph
  have he : g ∘ D.symm =ᶠ[𝓝 z] id := by
    filter_upwards [D.open_target.mem_nhds hz] with x hx using D.right_inv hx
  have h := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z ((D.smooth _ (D.map_target hz)).differentiableAt (by simp))
    ((D.inverse_smooth hz).differentiableAt (by simp)),fderiv_id] at h
  rw [(D.insertForm_near α (D.map_target hz)).self_of_nhds,FlatChart.restore,D.right_inv hz]
  change (α z).compContinuousLinearMap
    ((fderiv ℝ g (D.symm z)).comp (fderiv ℝ D.symm z)) = _
  rw [h]
  rfl

namespace Projective.Pole.Fitted

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n : ℕ} [Fact (finrank ℝ W = n+1+1)] {o : Orientation ℝ W (Fin (n+1+1))}
  {u : sphere (0 : W) 1} {H Z F B : W → ℝ} {t p : ℝ} {e : Plane n}
  (A : Fitted o u F B t e) {α : Plane n → Form (Plane n) k}

def insert (hα : ContDiff ℝ ∞ α) (hc : HasCompactSupport α) (hs : tsupport α ⊆ A.D.target) :
    SmoothForm (𝓡 (n+1)) (sphere (0 : W) 1) ℝ k :=
  poleForm o u (A.D.insertForm α) (A.D.smooth_insertForm hc hs hα)
    (A.D.compact_insertForm hc hs)

theorem pull_insert (hα : ContDiff ℝ ∞ α) (hc : HasCompactSupport α)
    (hs : tsupport α ⊆ A.D.target) {z : Plane n} (hz : z ∈ A.D.target) :
    parameterPull A.param (A.insert hα hc hs).val z = α z := by
  let β := A.insert hα hc hs
  have he := mpullback_comp_at ((A.D.inverse_smooth hz).contMDiffAt.mdifferentiableAt
    (by simp)) ((smooth_ψ o u _).mdifferentiableAt (by simp)) β.val
  refine he.trans ?_
  have hp : parameterPull (ψ o u) β.val = A.D.insertForm α := poleForm_pull _ _ _ _ _
  ext w
  erw [mpullback_apply,mfderiv_eq_fderiv]
  change parameterPull (ψ o u) β.val (A.D.symm z) _ = _
  rw [hp]
  exact congrArg (fun γ => γ w) (A.D.read_insert α hz)

theorem outside_insert (hα : ContDiff ℝ ∞ α) (hc : HasCompactSupport α)
    (hs : tsupport α ⊆ A.D.target) {v : sphere (0 : W) 1} (hv : v ∉ A.region) :
    (A.insert hα hc hs).val v = 0 := by
  change poleExtend o u (A.D.insertForm α) v = 0
  unfold poleExtend
  split_ifs with h
  · have hu : σ o u v ∉ A.D.source := fun hu => hv ⟨h,hu⟩
    ext w
    erw [mpullback_apply]
    change A.D.insertForm α (σ o u v) _ = _
    rw [(A.D.zero_insertForm hc hs hu).self_of_nhds]
    rfl
  · rfl

theorem absolute (A : Fitted o u (Z-H) (H + p • (Z-H)) t e)
    (hH : Support H) (hZ : Support Z) (hp : p ∈ Icc (0 : ℝ) 1) (ht : 0 < t)
    {α : Plane n → Form (Plane n) (k+1)}
    (hα : ContDiff ℝ ∞ α) (hc : HasCompactSupport α) (hs : tsupport α ⊆ A.D.target)
    (hi : ∀ z ∈ A.D.target, ⟪e,z⟫ = 0 → z ∈ tsupport α → pull (reflectionMap e) α = α) :
    let β := A.insert hα hc hs
    Absolute o H Z p t β.val ∧ Absolute o H Z p t (mextDerivₗ (𝓡 (n+1)) (k+1) β).val := by
  refine pole_absolute o u hH hZ hp ht (A.D.smooth_insertForm hc hs hα)
    (A.D.compact_insertForm hc hs) ?_
  intro x hx
  by_cases hm : x ∈ tsupport (A.D.insertForm α)
  · obtain ⟨z,hz,rfl⟩ := A.D.tsupport_insertForm hc hs hm
    have h' := A.D.map_target (hs hz)
    have hf := (A.boundary _ h').mpr hx
    exact A.D.absolute_insertForm hα
      (hi _ (hs hz) ((A.D.inverse_height (hs hz)).symm.trans hf) hz) h' hf
  · have he : A.D.insertForm α =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hm] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    rw [he.self_of_nhds,differential_zero _ he]
    exact ⟨rfl,rfl⟩

end Projective.Pole.Fitted

end

end Dar.Forms
