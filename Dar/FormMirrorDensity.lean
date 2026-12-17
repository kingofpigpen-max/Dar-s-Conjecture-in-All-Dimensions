module

public import Dar.FormMirrorMetric
public import Dar.FormPiece

@[expose] public section

/-!
# The principal estimate with the spherical density

In a fitted chart the metric density has precisely the reflection
invariance required in the half-space argument.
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

variable (A : Fitted o u F B t e) (hF : Defining F) (hB : Support B)
  (hs : SmoothAway F) (hb : SmoothAway B)

def formPair (k : ℕ) (z : Plane n) : Patch.Bilin (Plane n) k k :=
  let b := EuclideanSpace.basisFun (Fin (n+1)) ℝ
  let x := A.D.symm z
  let M := tensor (F ∘ lift o u) (B ∘ lift o u) x
  let L := (pullCLM (A.D.forward z) k).toLinearMap
  let G := (pullCLM M.inverse k).toLinearMap
  |(fderiv ℝ A.D.symm z).det| • ((density (n+1) (F ∘ lift o u) x)⁻¹ •
    ((components b M).det • ((alternatingFormInner (Plane n) k).comp (G.comp L) L)))

omit [FiniteDimensional ℝ W] in
theorem formPair_apply (z : Plane n) (a b : Form (Plane n) k) :
    A.formPair k z a b = A.pair z a b := by
  rw [pair,chartPair,div_eq_inv_mul]
  rfl

omit [FiniteDimensional ℝ W] in
include hF hB hs hb in
theorem formPair_regular (a b : Form (Plane n) k) (x : Plane n) (hx : x ∈ A.D.target) :
    ContDiffAt ℝ 1 (fun y => A.formPair k y a b) x := by
  simp only [formPair_apply]
  exact (A.pair_smooth hF hB hs hb (z := id) hx contDiffAt_id contDiffAt_const
    contDiffAt_const).of_le (by simp)

include hF hB hb in
theorem formPair_invariant
    (hreg : ∀ w, onSphere F w = t → mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere F) w ≠ 0)
    (z : Plane n) (hz : z ∈ A.D.target) (he : ⟪e,z⟫ = 0) (a b : Form (Plane n) k) :
    A.formPair k z (pullCLM (reflectionMap e) k a) (pullCLM (reflectionMap e) k b) =
      A.formPair k z a b := by
  have hn : 0 < (F ∘ lift o u) (A.D.symm z) := by
    rw [Function.comp_apply,lift_homogeneous o u hF.homogeneous]
    exact mul_pos (radius_pos o u _) (A.positive _ (A.D.map_target hz))
  have hm := (smooth_lift o u hb).contDiffAt (x := A.D.symm z)
  rw [formPair_apply,formPair_apply,pair,pair,chartPair_hessian _ hn.ne',
    chartPair_hessian _ hn.ne',
    pulled_mirror_weight _ (A.D.inverse_forward hz) (A.D.forward_inverse hz)
      (hessian_symm (hm.of_le (by simp))) (A.normal_orthogonal hF hB hz he hreg)]

end Fitted

namespace LocalChart

variable (L : LocalChart o F B t e) (hF : Defining F) (hB : Support B)
  (hs : SmoothAway F) (hb : SmoothAway B)

def zone : Halfspace.Patch e :=
  ⟨tsupport L.C.θ,L.patch,L.C.compact,L.measurable_patch,inter_subset_left,fun _ h => h.2.2⟩

abbrev coordsBasis (n : ℕ) := EuclideanSpace.basisFun (Fin (n+1)) ℝ

include hF hB hs hb in
theorem principal (φ : ContDiffBump (0 : Plane n))
    (hreg : ∀ w, onSphere F w = t → mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere F) w ≠ 0)
    (he : e = coordsBasis n 0) (k : ℕ) :
    ∃ M : ℝ, ∀ r (hr : 0 < r) (a : L.Input k) (b : L.Input (k+1)),
      |(∫ x in L.patch, L.A.pair x (extDeriv (regular e L.measurable_patch φ hr a) x) (b x)) +
        (∫ x in L.patch, Patch.dualPart (L.A.formPair (k+1)) (coordsBasis n) x (a x)
          (fderiv ℝ (regular e L.measurable_patch φ hr b) x))| ≤ M * ‖a‖ * ‖b‖ := by
  have h := L.zone.paired_bound φ (L.A.formPair (k+1)) (coordsBasis n) he
    L.A.D.open_target L.C.inside (L.A.formPair_regular hF hB hs hb)
    (L.A.formPair_invariant hF hB hb hreg)
  simp only [Fitted.formPair_apply] at h
  exact h

end LocalChart

end

end Dar.Forms.Projective.Pole
