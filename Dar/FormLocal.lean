module

public import Dar.FormBoundaryKernel

@[expose] public section

/-!
# Local expressions in a boundary chart

A component is a localized scalar coefficient on the reflected double.
The first-order terms occur in pairs. Terms in which a derivative
hits the cutoff, frame or density are of order zero.
-/

open MeasureTheory Filter Set
open scoped RealInnerProductSpace NNReal Topology

namespace Dar.Forms.Halfspace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H G : Type*} [NormedAddCommGroup H] [NormedAddCommGroup G]
  {e : E}

abbrev localMeasure (e : E) : Measure E := volume.restrict (side e)

structure Component (e : E) (H : Type*) [NormedAddCommGroup H] where
  sign : ℝ
  square : sign * sign = 1
  coeff : H → E → ℝ
  parity : ∀ a x, coeff a (mirror e x) = sign * coeff a x
  integrable : ∀ a, Integrable (coeff a)
  mem : ∀ a, MemLp (coeff a) 2 volume
  C : ℝ≥0
  bound : ∀ a, (eLpNorm (coeff a) 2 (localMeasure e)).toReal ≤ (C : ℝ) * ‖a‖

variable (φ : ContDiffBump (0 : E))

namespace Component

variable (A : Component e H)

def base (a : H) : Lp ℝ 2 (localMeasure e) :=
  ((A.mem a).restrict (side e)).toLp (A.coeff a)

theorem smoothing_bound {r : ℝ} (hr : 0 < r) (a : H) :
    eLpNorm (smooth e A.sign φ hr (A.coeff a)) 2 (localMeasure e) ≤
    eLpNorm (A.coeff a) 2 volume := by
  have hσ : |A.sign| = 1 := by
    rw [← Real.sqrt_sq_eq_abs,pow_two,A.square,Real.sqrt_one]
  have hc := Kernel.mollify_smooth φ hr ((A.mem a).locallyIntegrable (by norm_num))
  refine (eLpNorm_restrict_le _ _ _ _).trans ?_
  refine (Kernel.project_bound (mirror e).toContinuousLinearEquiv A.sign
    (mirror e).measurePreserving (by norm_num) hσ hc.continuous.aestronglyMeasurable).trans ?_
  exact TauCeti.eLpNorm_normed_convolution_le ENNReal.ofNat_ne_top
    (Kernel.rescale φ hr) (A.mem a)

theorem smoothing_mem {r : ℝ} (hr : 0 < r) (a : H) :
    MemLp (smooth e A.sign φ hr (A.coeff a)) 2 (localMeasure e) :=
  (A.smoothing_bound φ hr a).trans_lt (A.mem a).eLpNorm_lt_top

def smoothed {r : ℝ} (hr : 0 < r) (a : H) : Lp ℝ 2 (localMeasure e) :=
  (A.smoothing_mem φ hr a).toLp _

theorem smoothed_limit {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) (ht : Tendsto r atTop atTop)
    (a : H) : Tendsto (fun i => A.smoothed φ (hr i) a) atTop (𝓝 (A.base a)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun i => A.smoothing_mem φ (hr i) a)
    _ ((A.mem a).restrict (side e))).mpr
  exact smooth_tendsto e φ hr ht A.square (A.mem a) (A.parity a)

theorem norm_base (a : H) : ‖A.base a‖ ≤ (A.C : ℝ) * ‖a‖ := by
  unfold base
  rw [Lp.norm_toLp]
  exact A.bound a

theorem norm_smoothed (he : e ≠ 0) {r : ℝ} (hr : 0 < r) (a : H) :
    ‖A.smoothed φ hr a‖ ≤ Real.sqrt 2 * ((A.C : ℝ) * ‖a‖) := by
  unfold smoothed
  rw [Lp.norm_toLp]
  refine (ENNReal.toReal_mono (A.mem a).eLpNorm_ne_top (A.smoothing_bound φ hr a)).trans ?_
  rw [norm_double e he (A.mem a) A.square (A.parity a)]
  exact mul_le_mul_of_nonneg_left (A.bound a) (by positivity)

end Component

/-- A coefficient of the principal symbol, in a chart adapted to
the boundary. The reflected coefficient is determined by the parity
of the two components and the chosen direction. -/
structure Principal (e : E) (H G : Type*) [NormedAddCommGroup H] [NormedAddCommGroup G] where
  input : Component e H
  test : Component e G
  v : E
  τ : ℝ
  direction : mirror e v = τ • v
  f : E → ℝ
  K : ℝ≥0
  lipschitz : LipschitzOnWith K f (side e)
  boundary : ∀ x, ⟪e,x⟫ = 0 → input.sign * test.sign * τ * f x = f x
  normal : τ * τ = 1
  input_integrable : ∀ a, Integrable (fun x =>
    extend e (input.sign * test.sign * τ) f x * input.coeff a x)
  test_integrable : ∀ y, Integrable (fun x =>
    extend e (input.sign * test.sign * τ) f x * test.coeff y x)

namespace Principal

variable (P : Principal e H G)

def value {r : ℝ} (hr : 0 < r) (a : H) (y : G) : ℝ :=
  (∫ x in side e, fderiv ℝ (smooth e P.input.sign φ hr (P.input.coeff a)) x P.v *
    (P.f x * P.test.coeff y x)) +
  (∫ x in side e, fderiv ℝ (smooth e P.test.sign φ hr (P.test.coeff y)) x P.v *
    (P.f x * P.input.coeff a x))

def constant : ℝ :=
  (P.K : ℝ) * (Kernel.moment volume (φ.normed volume) P.v).toReal * P.input.C * P.test.C

theorem estimate (he : e ≠ 0) {r : ℝ} (hr : 0 < r) (a : H) (y : G) :
    |P.value φ hr a y| ≤ P.constant φ * ‖a‖ * ‖y‖ := by
  let s := P.input.sign * P.test.sign * P.τ
  have hs : s * s = 1 := by
    rw [show s * s = P.input.sign * P.input.sign * (P.test.sign * P.test.sign) *
      (P.τ * P.τ) from by unfold s; ring,P.input.square,P.test.square,P.normal]
    ring
  have hs' : |s| = 1 := by rw [← Real.sqrt_sq_eq_abs,pow_two,hs,Real.sqrt_one]
  have hf := extend_lipschitz e hs' P.boundary P.lipschitz
  have h := half_commutator e he φ hr P.direction P.input.square P.test.square
    (P.input.parity a) (P.test.parity y) (extend_parity e hs P.boundary) hf
    (P.input.mem a) (P.test.mem y) (P.input.integrable a) (P.test.integrable y)
    (P.input_integrable a) (P.test_integrable y)
  have hae : ∀ᵐ x ∂volume.restrict (side e), P.f x = extend e s P.f x := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (side e) from
      (isClosed_le continuous_const (by fun_prop)).measurableSet)] with x hx
    exact (ite_eq_left (show 0 ≤ ⟪e,x⟫ from hx)).symm
  unfold value
  refine le_trans (le_of_eq (congrArg abs (congrArg₂ (· + ·) ?_ ?_))) (h.trans ?_)
  · apply integral_congr_ae
    filter_upwards [hae] with x hx
    rw [hx]
  · apply integral_congr_ae
    filter_upwards [hae] with x hx
    rw [hx]

  · refine (mul_le_mul (mul_le_mul_of_nonneg_left (P.input.bound a)
      (show 0 ≤ (P.K : ℝ) * (Kernel.moment volume (φ.normed volume) P.v).toReal by positivity))
      (P.test.bound y) ENNReal.toReal_nonneg (by positivity)).trans_eq ?_
    unfold constant
    ring

end Principal

/-- The three types of summand in a localized first-order pairing.
Bounded factors in a zeroth-order term can be included in the
component on which there is no smoothing. -/
inductive Term (e : E) (H G : Type*) [NormedAddCommGroup H] [NormedAddCommGroup G]
  | principal (P : Principal e H G)
  | left (A : Component e H) (B : Component e G)
  | right (A : Component e H) (B : Component e G)

namespace Term

variable (T : Term e H G)

def value {r : ℝ} (hr : 0 < r) (a : H) (y : G) : ℝ :=
  match T with
  | .principal P => P.value φ hr a y
  | .left A B => ⟪A.smoothed φ hr a,B.base y⟫
  | .right A B => ⟪A.base a,B.smoothed φ hr y⟫

def constant : ℝ :=
  match T with
  | .principal P => P.constant φ
  | .left A B | .right A B => Real.sqrt 2 * A.C * B.C

theorem estimate (he : e ≠ 0) {r : ℝ} (hr : 0 < r) (a : H) (y : G) :
    |T.value φ hr a y| ≤ T.constant φ * ‖a‖ * ‖y‖ := by
  cases T with
  | principal P => exact P.estimate φ he hr a y
  | left A B =>
    unfold value constant
    apply (abs_real_inner_le_norm _ _).trans
    exact (mul_le_mul (A.norm_smoothed φ he hr a) (B.norm_base y)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  | right A B =>
    unfold value constant
    apply (abs_real_inner_le_norm _ _).trans
    exact (mul_le_mul (A.norm_base a) (B.norm_smoothed φ he hr y)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)

end Term

end

end Dar.Forms.Halfspace
