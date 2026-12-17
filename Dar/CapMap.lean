module

public import Dar.OldContinuity
public import Dar.CapMeasure

@[expose] public section

/-!
# The moment map of a cap

Assign the new face entirely to the second measure. A zero of the
first moment then balances both measures on each of the two pieces.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Cut
open Competitor

variable {n : ℕ} {C : ConvexBody (E n)}
variable (hC : (interior (C : Set (E n))).Nonempty)
variable (μ ν : Measure (U n)) (u : U n) (p : Ioo (0 : ℝ) 1)

noncomputable def other (p : Ioo (0 : ℝ) 1) : Ioo (0 : ℝ) 1 :=
  ⟨1-p.val, Ioo.one_sub_mem p.property⟩

noncomputable def inherited :=
  share (areaMeasure (n-1) C) μ (old (capBody hC u p) (-u))

noncomputable def face :=
  (areaMeasure (n-1) (capBody hC u p) {-u}) • Measure.dirac (-u)

noncomputable def augmented := inherited hC ν u p + face hC u p

noncomputable def V :=
  moment (areaMeasure (n-1) C) μ (old (capBody hC u p) (-u))

theorem continuous_V [IsFiniteMeasure μ] :
    Continuous (fun z : U n × Ioo (0 : ℝ) 1 => V hC μ z.1 z.2) :=
  continuous_moment (μ := μ)
    (fun z : U n × Ioo (0 : ℝ) 1 => old (capBody hC z.1 z.2) (-z.1))
    (fun z => old_cap_le hC z.1 z.2) (continuous_old_cap hC)

variable {μ ν} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem inherited_le (hμ : μ ≤ areaMeasure (n-1) C) : inherited hC μ u p ≤ μ :=
  share_le hμ (old_cap_le hC u p)

theorem V_mem (hμ : μ ≤ areaMeasure (n-1) C) :
    V hC μ u p ∈ Submodule.span ℝ (Subtype.val '' μ.support) :=
  moment_mem hμ (old_cap_le hC u p)

theorem inherited_add (hμ : μ ≤ areaMeasure (n-1) C) :
    inherited hC μ u p + inherited hC μ (-u) (other p) = μ := by
  unfold inherited other
  rw [neg_neg,add_comm]
  exact share_add hμ (old_cap hC u p).1

theorem V_neg (hμ : μ ≤ areaMeasure (n-1) C) (hb : (∫ v : U n, v.val ∂μ) = 0) :
    V hC μ (-u) (other p) = -V hC μ u p := by
  unfold V other
  rw [neg_neg]
  exact eq_neg_of_add_eq_zero_left (moment_add hμ (old_cap hC u p).1 hb)

theorem cap_split (hs : areaMeasure (n-1) C = μ + ν) :
    areaMeasure (n-1) (capBody hC u p) = inherited hC μ u p + augmented hC ν u p := by
  unfold augmented inherited face
  rw [← add_assoc,share_sum hs (old_cap_le hC u p),old_add_new]

theorem balanced (hs : areaMeasure (n-1) C = μ + ν)
    (hz : V hC μ u p = 0) :
    (∫ v : U n, v.val ∂augmented hC ν u p) = 0 := by
  have he := cap_split hC u p hs
  have hi : Integrable (fun v : U n => v.val) (areaMeasure (n-1) (capBody hC u p)) :=
    continuous_subtype_val.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hv := integral_coe_areaMeasure_eq_zero (n-1) (capBody hC u p)
  change (∫ v : U n, v.val ∂inherited hC μ u p) = 0 at hz
  rw [he] at hi hv
  rw [integral_add_measure hi.left_of_add_measure hi.right_of_add_measure,hz,zero_add] at hv
  exact hv

end Dar.Cut
