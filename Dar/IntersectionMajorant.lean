module

public import Dar.IntersectionPatch
public import Dar.ActionCompact

@[expose] public section

/-!
# An integrable majorant for the transferred field

On the inherited sector the majorant is exactly the old integrand.
On the remaining strict normals it is a constant independent of the
radius. Both terms are nonnegative almost everywhere.
-/

open MeasureTheory Set ConvexBody Filter Topology Metric
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary.Intersection
open Competitor

variable {n : ℕ} {K L C Y : ConvexBody (E n)} {t r β : ℝ} {x y z o : E n} {u v : U n}

variable {k : ℕ} {J : Set (U n)} {M : ℝ} {g : U n → ℝ} {ω : U n → Blade n k}

noncomputable def density (C : ConvexBody (E n)) (g : U n → ℝ) (ω : U n → Blade n k)
    (z : U n × E n) := (g z.1)^(k+1) * ⟪curvature C k z.2 (ω z.1),ω z.1⟫

noncomputable def majorant (K L C : ConvexBody (E n)) (J : Set (U n))
    (g : U n → ℝ) (ω : U n → Blade n k) (M : ℝ) : U n × E n → ℝ :=
  (Prod.fst ⁻¹' (sectorL K L C ∩ J)).indicator (density C g ω) +
    (Prod.fst ⁻¹' edge K L C).indicator (fun _ => M)

theorem constant_bound (hg : Continuous g) (hw : Continuous ω) (t : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u v : U n, g u * ((2/t)*g v)^k * ‖ω v‖^2 ≤ M := by
  let f := fun z : U n × U n => g z.1 * ((2/t)*g z.2)^k * ‖ω z.2‖^2
  have h : Continuous f := by unfold f; fun_prop
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  refine ⟨|M|,abs_nonneg _,fun u v => ?_⟩
  exact (Real.le_norm_self (f (u,v))).trans ((hM _ (mem_univ _)).trans (le_abs_self _))

variable [NeZero n]

theorem majorant_integrable (hn : 2 ≤ n) (hC : (interior (C : Set (E n))).Nonempty)
    (hr : 0 < r) (hJ : MeasurableSet J) (hg : Continuous g) (hw : Continuous ω)
    (K L : ConvexBody (E n)) (M : ℝ) :
    Integrable (majorant K L C J g ω M) (joint (C+r • unitBall n)) := by
  have hi := hC.mono (interior_mono (parallel_subset C r))
  let := joint_finite hn hi
  have hI : Integrable (density C g ω) (joint (C+r • unitBall n)) :=
    Smoothing.action_integrable hn hr rfl hi (hg.pow (k+1)) hw
  exact (hI.indicator (measurable_fst ((measurable_sectorL K L C).inter hJ))).add
    ((integrable_const M).indicator (measurable_fst (measurable_edge K L C)))

theorem majorant_nonneg (hn : 2 ≤ n) (hC : (interior (C : Set (E n))).Nonempty)
    (hr : 0 < r) (hp : ∀ u ∈ J, 0 ≤ g u) (hM : 0 ≤ M)
    (K L : ConvexBody (E n)) (ω : U n → Blade n k) :
    ∀ᵐ z ∂joint (C+r • unitBall n), 0 ≤ majorant K L C J g ω M z := by
  have hi := hC.mono (interior_mono (parallel_subset C r))
  filter_upwards [curvature_positive_ae_joint hn hr hi k] with z hz
  rw [majorant,Pi.add_apply]
  apply add_nonneg
  · by_cases h : z.1 ∈ sectorL K L C ∩ J
    · rw [indicator_of_mem (mem_preimage.mpr h)]
      exact mul_nonneg (pow_nonneg (hp _ h.2) _) (hz.2 _)
    · rw [indicator_of_notMem (show z ∉ Prod.fst ⁻¹' (sectorL K L C ∩ J) from h)]
  · exact indicator_nonneg (fun _ _ => hM) z

theorem majorant_total (hn : 2 ≤ n) (hC : (interior (C : Set (E n))).Nonempty)
    (hr : 0 < r) (hJ : MeasurableSet J) (hg : Continuous g) (hw : Continuous ω)
    (K L : ConvexBody (E n)) (M : ℝ) :
    (∫ z, majorant K L C J g ω M z ∂joint (C+r • unitBall n)) =
      (∫ z in Prod.fst ⁻¹' (sectorL K L C ∩ J), density C g ω z ∂joint (C+r • unitBall n)) +
      (joint (C+r • unitBall n)).real (Prod.fst ⁻¹' edge K L C) * M := by
  have hi := hC.mono (interior_mono (parallel_subset C r))
  let := joint_finite hn hi
  have hI : Integrable (density C g ω) (joint (C+r • unitBall n)) :=
    Smoothing.action_integrable hn hr rfl hi (hg.pow (k+1)) hw
  have hs : MeasurableSet (Prod.fst ⁻¹' (sectorL K L C ∩ J) : Set (U n × E n)) :=
    measurable_fst ((measurable_sectorL K L C).inter hJ)
  have he : MeasurableSet (Prod.fst ⁻¹' edge K L C : Set (U n × E n)) :=
    measurable_fst (measurable_edge K L C)
  simp only [majorant,Pi.add_apply]
  rw [integral_add (hI.indicator hs) ((integrable_const M).indicator he),
    integral_indicator hs,integral_indicator he,setIntegral_const,smul_eq_mul]

end Dar.Boundary.Intersection
