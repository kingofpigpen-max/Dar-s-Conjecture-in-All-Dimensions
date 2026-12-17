module

public import Dar.CurvatureConditional

@[expose] public section

/-!
# Curvature paid by the contact measures

For either contact family the expectation on a face dominates the
exterior power at its barycenter. Exceptional points are null for
the lift by domination by the corresponding boundary area.
-/

open MeasureTheory ProbabilityTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Dar.Boundary
open Competitor Perturbed Coupling

namespace RegularPair
variable {n k : ℕ} [NeZero n] {w ε : ℝ} {K₀ L₀ K L Y : ConvexBody (E n)}
    {s t : ℝ} (P : RegularPair w ε K₀ L₀)

variable (D : Decomposition P.label P.ΛK P.ΛL P.ΛD P.τK P.τL)

theorem curvature_left (hn : 2 ≤ n) (hs : 0 < s) (he : P.K = Y+s • unitBall n)
    (k : ℕ) :
    ∀ᵐ i ∂P.ΛK, ∀ v : Blade n k, ⟪curvature Y k (P.label i).2 v,v⟫ ≤
      ∫ j, ⟪curvature Y k (P.label j).2 v,v⟫ ∂D.left i := by
  have hi : (interior (↑(Y+s • unitBall n) : Set (E n))).Nonempty := by
    rw [← he]
    exact ⟨0,P.originK⟩
  have hd : ∀ᵐ i ∂P.ΛK, DifferentiableAt ℝ (gauss Y) (P.label i).2 := by
    apply ae_of_ae_map P.label_continuous.measurable.aemeasurable (p :=
      fun z => DifferentiableAt ℝ (gauss Y) z.2)
    rw [P.map_ΛK hn]
    apply Measure.ae_smul_measure
    apply ae_mono (P.contact_le_left hn)
    rw [he]
    exact gauss_ae_joint hn hs hi
  have h := P.conditional_cost hn ⟨0,P.originK⟩ hs he k (P.map_τK hn)
    ((Measure.le_add_right le_rfl).trans D.boundLeft) (P.left_face D hn)
  filter_upwards [h,hd,P.source_left hn,D.meanLeft] with i hh hdi hi' hm
  intro v
  rw [← hh.2 v]
  have hx := hi'.2
  have hc := hh.1
  rw [hm] at hc
  rw [he] at hx hc
  exact curvature_le hs hx hdi hc v

theorem curvature_right (hn : 2 ≤ n) (hs : 0 < s) (he : P.L = Y+s • unitBall n)
    (k : ℕ) :
    ∀ᵐ i ∂P.ΛL, ∀ v : Blade n k, ⟪curvature Y k (P.label i).2 v,v⟫ ≤
      ∫ j, ⟪curvature Y k (P.label j).2 v,v⟫ ∂D.right i := by
  have hi : (interior (↑(Y+s • unitBall n) : Set (E n))).Nonempty := by
    rw [← he]
    exact ⟨0,P.originL⟩
  have hd : ∀ᵐ i ∂P.ΛL, DifferentiableAt ℝ (gauss Y) (P.label i).2 := by
    apply ae_of_ae_map P.label_continuous.measurable.aemeasurable (p :=
      fun z => DifferentiableAt ℝ (gauss Y) z.2)
    rw [P.map_ΛL hn]
    apply Measure.ae_smul_measure
    apply ae_mono (P.contact_le_right hn)
    rw [he]
    exact gauss_ae_joint hn hs hi
  have h := P.conditional_cost hn ⟨0,P.originL⟩ hs he k (P.map_τL hn)
    ((Measure.le_add_right le_rfl).trans D.boundRight) (P.right_face D hn)
  filter_upwards [h,hd,P.source_right hn,D.meanRight] with i hh hdi hi' hm
  intro v
  rw [← hh.2 v]
  have hx := hi'.2
  have hc := hh.1
  rw [hm] at hc
  rw [he] at hx hc
  exact curvature_le hs hx hdi hc v

theorem gauss_ae_sum (hn : 2 ≤ n) (hσ : 0 < σ ε (P.K+P.L)) :
    ∀ᵐ i ∂P.ΛD, DifferentiableAt ℝ (gauss (P.K+P.L))
      ((P.label i).2 + σ ε (P.K+P.L) • (P.label i).1.val) := by
  let b := σ ε (P.K+P.L)
  let f := fun z : U n × E n => z.2 + b • z.1.val
  have hf : Continuous f := by unfold f; fun_prop
  apply ae_of_ae_map P.label_continuous.measurable.aemeasurable (p :=
    fun z => DifferentiableAt ℝ (gauss (P.K+P.L)) (f z))
  rw [P.map_ΛD hn]
  apply Measure.ae_smul_measure
  apply (ae_map_iff (continuous_unshift b).measurable.aemeasurable
    (hf.measurable (measurableSet_of_differentiableAt ℝ (gauss (P.K+P.L))))).mpr
  have hi : (interior (↑(P.K+P.L+b • unitBall n) : Set (E n))).Nonempty :=
    ⟨0,interior_Z_sum P.originK P.originL ε⟩
  filter_upwards [gauss_ae_joint hn hσ hi] with z hz
  simpa [f,unshift] using hz

end RegularPair
end Dar.Boundary
