module

public import Dar.FormMirrorCoordinates

@[expose] public section

/-!
# A principal pair in reflection coordinates

The undifferentiated coordinate vanishes off the patch in
the positive half-space. This reduces the two terms in the
half-space estimate to integrals over the same patch.
-/

open Module Filter Set MeasureTheory
open scoped Topology RealInnerProductSpace NNReal ContDiff

namespace Dar.Forms.Halfspace.Patch

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {e : E} (P : Patch e) {k l : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  (F : Frame (pullCLM (reflectionMap e) k) ι)
  (G : Frame (pullCLM (reflectionMap e) l) κ)
  (φ : ContDiffBump (0 : E)) {r : ℝ} (hr : 0 < r)

variable {v : E} {τ : ℝ} {f : E → ℝ} {C : ℝ≥0}

theorem restrict_pair (i : ι) (j : κ) (a : P.Data k) (b : P.Data l) :
    (∫ x in side e, fderiv ℝ (smooth e (F.sign i) φ hr (P.coeff F i a)) x v *
      (f x * P.coeff G j b x)) =
    ∫ x in P.s, F.coord i (fderiv ℝ (regular e P.measurable φ hr a) x v) *
      (f x * G.coord j (b x)) := by
  have h : MeasurableSet (side e) :=
    (isClosed_le continuous_const (by fun_prop)).measurableSet
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero h
    (show P.s ⊆ side e from fun x hx => (P.positive x hx).le)]
  · refine setIntegral_congr_fun P.measurable fun x hx => ?_
    rw [P.diff_coord F φ hr,coeff,P.doubled_eq b hx]
  intro x hx
  simp only [coeff,P.doubled_side b hx.1,indicator_of_notMem hx.2,map_zero,mul_zero]

theorem coordinate_bound (he : e ≠ 0) (i : ι) (j : κ)
    (hv : mirror e v = τ • v) (ht : τ * τ = 1)
    (hf : LipschitzOnWith C f (side e))
    (hb : ∀ x, ⟪e,x⟫ = 0 → F.sign i * G.sign j * τ * f x = f x) :
    ∃ M : ℝ, ∀ r (hr : 0 < r) (a : P.Data k) (b : P.Data l),
      |(∫ x in P.s, F.coord i (fderiv ℝ (regular e P.measurable φ hr a) x v) *
        (f x * G.coord j (b x))) +
        (∫ x in P.s, G.coord j (fderiv ℝ (regular e P.measurable φ hr b) x v) *
        (f x * F.coord i (a x)))| ≤ M * ‖a‖ * ‖b‖ := by
  have hp : |F.sign i * G.sign j * τ| = 1 := by
    rw [← Real.sqrt_sq_eq_abs,mul_pow,mul_pow,pow_two,pow_two,pow_two,F.square,G.square,ht]
    norm_num
  have hc := (extend_lipschitz e hp hb hf).continuous
  let T : Principal e (P.Data k) (P.Data l) :=
    ⟨P.component F i,P.component G j,v,τ,hv,f,C,hf,hb,ht,
      fun a => P.coeff_integrable F i a hc,fun b => P.coeff_integrable G j b hc⟩
  refine ⟨T.constant φ,fun _ hr a b => ?_⟩
  rw [← P.restrict_pair F G φ hr i j a b,← P.restrict_pair G F φ hr j i b a]
  exact T.estimate φ he hr a b

end

end Dar.Forms.Halfspace.Patch
