module

public import Dar.FormMirrorErrors

@[expose] public section

/-!
# The local estimate with input and output cutoffs

The cutoff applied to one output is the input weight for the
other form. These crossed weights give the same pair of localized
forms in both principal terms.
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

def Scaled (a c : L.Input k) : Prop :=
  ∀ᵐ x ∂volume.restrict L.patch, c x = θ x • a x

include hθ in
theorem scale_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a c : L.Input k, L.Scaled θ a c → ‖c‖ ≤ C * ‖a‖ := by
  have hc : ContinuousOn θ (tsupport L.C.θ) :=
    fun z hz => (hθ _ (L.C.inside hz)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := IsCompact.exists_bound_of_continuousOn L.C.compact hc
  refine ⟨max C 0,le_max_right _ _,fun a c h => Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
  filter_upwards [ae_restrict_mem L.measurable_patch,h] with x hx he
  rw [he,norm_smul]
  exact mul_le_mul_of_nonneg_right ((hC _ hx.1).trans (le_max_left _ _)) (norm_nonneg _)

def DifferentialTerm (c : L.Input k) (b : L.Input (k+1)) (f : Plane n → ℝ) : Prop :=
  IntegrableOn f L.patch ∧ ∀ᵐ x ∂volume.restrict L.patch, f x =
    L.A.pair x (extDeriv (fun z => θ z • regular e L.measurable_patch φ hr c z) x) (b x)

def TraceTerm (a : L.Input k) (d : L.Input (k+1)) (f : Plane n → ℝ) : Prop :=
  IntegrableOn f L.patch ∧ ∀ᵐ x ∂volume.restrict L.patch, f x =
    L.A.tracePair θ x (a x) (regular e L.measurable_patch φ hr d)

include hF hB hs hb hθ in
theorem differential_error (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r (hr : 0 < r) (c : L.Input k) (b d : L.Input (k+1)),
      L.Scaled θ b d → ∀ f, L.DifferentialTerm θ φ hr c b f →
      |(∫ x in L.patch, f x) - ∫ x in L.patch, L.leadingD φ hr c d x| ≤ C * ‖c‖ * ‖b‖ := by
  obtain ⟨C,hC,h⟩ := L.frozenD_bound hF hB hs hb θ hθ k
  refine ⟨C * L.zone.size k,mul_nonneg hC (L.zone.size_nn _),fun r hr c b d hd f hf => ?_⟩
  rw [← integral_sub hf.1 (L.leading_integrable hF hB hs hb φ hr c d).1]
  refine L.zone.order_zero φ hr hC c b ?_
  filter_upwards [ae_restrict_mem L.measurable_patch,hf.2,hd] with x hx he he'
  have hm := (regular_smooth e L.measurable_patch φ hr c).differentiable (by simp) x
  change |f x - L.leadingD φ hr c d x| ≤ _
  rw [he,L.A.differential_split θ (hθ x hx.2.1) hm,leadingD,he',add_sub_cancel_right]
  exact h x hx _ _

include hF hB hs hb hθ in
theorem trace_error (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r (hr : 0 < r) (a c : L.Input k) (d : L.Input (k+1)),
      L.Scaled θ a c → ∀ f, L.TraceTerm θ φ hr a d f →
      |(∫ x in L.patch, f x) - ∫ x in L.patch, L.leadingT φ hr c d x| ≤ C * ‖a‖ * ‖d‖ := by
  obtain ⟨C,hC,h⟩ := L.frozenTrace_bound hF hB hs hb θ hθ k
  refine ⟨C * L.zone.size (k+1),mul_nonneg hC (L.zone.size_nn _),fun r hr a c d hc f hf => ?_⟩
  rw [← integral_sub hf.1 (L.leading_integrable hF hB hs hb φ hr c d).2,mul_right_comm _ ‖a‖]
  refine L.zone.order_zero φ hr hC d a ?_
  filter_upwards [ae_restrict_mem L.measurable_patch,hf.2,hc] with x hx he he'
  have hm := (regular_smooth e L.measurable_patch φ hr d).differentiable (by simp) x
  change |f x - L.leadingT φ hr c d x| ≤ _
  rw [he,L.A.tracePair_split θ hx.2.1 (hθ x hx.2.1) _ hm,leadingT,he',
    add_sub_cancel_right]
  exact (h x hx (a x) (regular e L.measurable_patch φ hr d x)).trans_eq
    (congrArg (C * ·) (mul_comm _ _))

private theorem triple_bound {p q r s A B C : ℝ}
    (hp : |p+q| ≤ A) (hr : |r-p| ≤ B) (hs : |s-q| ≤ C) :
    |r+s| ≤ A+B+C := by
  rw [show r+s = (p+q)+(r-p)+(s-q) by ring]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add hp hr)) hs)

include hF hB hs hb hθ in
theorem mirror_estimate
    (η : Plane n → ℝ) (hη : ∀ z ∈ L.A.D.target, ContDiffAt ℝ ∞ η z)
    (hreg : ∀ w, onSphere F w = t → mfderiv (𝓡 (n+1)) 𝓘(ℝ, ℝ) (onSphere F) w ≠ 0)
    (he : e = coordsBasis n 0) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r (hr : 0 < r) (a c : L.Input k) (b d : L.Input (k+1)),
      L.Scaled η a c → L.Scaled θ b d →
      ∀ f g, L.DifferentialTerm θ φ hr c b f → L.TraceTerm η φ hr a d g →
        |(∫ x in L.patch, f x) + ∫ x in L.patch, g x| ≤ C * ‖a‖ * ‖b‖ := by
  obtain ⟨C,hC⟩ := L.principal hF hB hs hb φ hreg he k
  obtain ⟨D,hD,h₁⟩ := L.differential_error hF hB hs hb θ hθ φ k
  obtain ⟨T,hT,h₂⟩ := L.trace_error hF hB hs hb η hη φ k
  obtain ⟨M,hM,h₃⟩ := L.scale_bound η hη k
  obtain ⟨N,hN,h₄⟩ := L.scale_bound θ hθ (k+1)
  refine ⟨|C| * M * N + D * M + T * N,by positivity,fun r hr a c b d hc hd f g hf hg => ?_⟩
  have h₅ := (hC r hr c d).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg c)) (norm_nonneg d))
  have h₆ := triple_bound h₅ (h₁ r hr c b d hd f hf) (h₂ r hr a c d hc g hg)
  refine (h₆.trans (add_le_add (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left (h₃ a c hc) (abs_nonneg C)) (h₄ b d hd)
      (norm_nonneg d) (by positivity))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h₃ a c hc) hD) (norm_nonneg b)))
    (mul_le_mul_of_nonneg_left (h₄ b d hd) (by positivity)))).trans_eq ?_
  ring

end LocalChart

end

end Dar.Forms.Projective.Pole
