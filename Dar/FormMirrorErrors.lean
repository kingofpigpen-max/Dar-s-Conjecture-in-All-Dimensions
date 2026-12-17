module

public import Dar.FormMirrorSmooth

@[expose] public section

/-!
# Bounds for the two remainders
-/

open Module Metric Filter TauCeti Set MeasureTheory TopologicalSpace ContinuousLinearMap
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

open Halfspace Vanishing

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n k : ℕ} [Fact (finrank ℝ W = n+1+1)] {o : Orientation ℝ W (Fin (n+1+1))}
  {u : sphere (0 : W) 1} {H Z F B : W → ℝ} {t p : ℝ} {e z : Plane n}

namespace LocalChart

variable (L : LocalChart o F B t e) (hF : Defining F) (hB : Support B)
  (hs : SmoothAway F) (hb : SmoothAway B)
  (θ : Plane n → ℝ) (hθ : ∀ z ∈ L.A.D.target, ContDiffAt ℝ ∞ θ z)
  (φ : ContDiffBump (0 : Plane n)) {r : ℝ} (hr : 0 < r)

include hF hB hs hb hθ in
theorem frozenD_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ L.patch, ∀ a : Form (Plane n) k, ∀ b,
      |L.A.frozenD θ z a b| ≤ C * (‖a‖ * ‖b‖) := by
  have hc (a b) : ContinuousOn (fun z => L.A.frozenLower θ k z a b) (tsupport L.C.θ) :=
    fun z hz => (L.A.frozenD_smooth θ hF hB hs hb hθ a b
      (L.C.inside hz)).continuousAt.continuousWithinAt
  obtain ⟨C,hC,h⟩ := bilinear_bound _ L.C.compact hc
  exact ⟨C,hC,fun _ hz => h _ hz.1⟩

include hF hB hs hb hθ in
theorem frozenTrace_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ L.patch, ∀ a : Form (Plane n) k, ∀ b,
      |L.A.frozenTrace θ z a b| ≤ C * (‖a‖ * ‖b‖) := by
  have hc (a b) : ContinuousOn (fun z => L.A.frozenUpper θ k z a b) (tsupport L.C.θ) := by
    refine ContinuousOn.congr (fun z hz => (L.A.frozenTrace_smooth θ hF hB hs hb hθ a b
      (L.C.inside hz)).continuousAt.continuousWithinAt) ?_
    exact fun z hz => L.A.frozenUpper_eq θ (L.C.inside hz) (hθ _ (L.C.inside hz)) a b
  obtain ⟨C,hC,h⟩ := bilinear_bound _ L.C.compact hc
  refine ⟨C,hC,fun z hz a b => ?_⟩
  rw [← L.A.frozenUpper_eq θ hz.2.1 (hθ z hz.2.1)]
  exact h _ hz.1 a b

def leadingD (a : L.Input k) (b : L.Input (k+1)) (x : Plane n) :=
  L.A.pair x (extDeriv (regular e L.measurable_patch φ hr a) x) (b x)

def leadingT (a : L.Input k) (b : L.Input (k+1)) (x : Plane n) :=
  Patch.dualPart (L.A.formPair (k+1)) (coordsBasis n) x (a x)
    (fderiv ℝ (regular e L.measurable_patch φ hr b) x)

include hF hB hs hb in
theorem leading_integrable (a : L.Input k) (b : L.Input (k+1)) :
    IntegrableOn (L.leadingD φ hr a b) L.patch ∧ IntegrableOn (L.leadingT φ hr a b) L.patch := by
  let d := coordsBasis n
  let M (i : Fin (n+1)) (x : Plane n) := (L.A.formPair (k+1) x).comp (exterior (d i))
  have hc i (u v) : ContinuousOn (fun z => M i z u v) L.zone.K :=
    fun x hx => (L.A.formPair_regular hF hB hs hb (exterior (d i) u) v x
      (L.C.inside hx)).continuousAt.continuousWithinAt
  have he (x : Plane n) : L.leadingD φ hr a b x =
      ∑ i, M i x (fderiv ℝ (regular e L.measurable_patch φ hr a) x (d i)) (b x) := by
    rw [leadingD,← Fitted.formPair_apply]
    change L.A.formPair (k+1) x (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Plane n) ℝ
      (fderiv ℝ (regular e L.measurable_patch φ hr a) x)) _ = _
    rw [alternation d,map_sum,LinearMap.sum_apply]
    rfl
  constructor
  · rw [show L.leadingD φ hr a b = _ from funext he]
    exact integrable_finsetSum _ fun i _ => L.zone.matrix_integrable φ hr (M i) (d i) (hc i) a b
  exact integrable_finsetSum Finset.univ fun i _ => L.zone.matrix_integrable φ hr
    (fun x => (M i x).flip) (d i) (fun u v => hc i v u) b a

end LocalChart

end

end Dar.Forms.Projective.Pole
