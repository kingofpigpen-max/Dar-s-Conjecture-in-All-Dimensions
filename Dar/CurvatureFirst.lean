module

public import Dar.CurvatureUpper

@[expose] public section

/-!
# The separate curvature inequalities on the entire sphere

Each conditional expectation over a face dominates the curvature
of the enlarged sum. Testing on sets of normals gives two operator
inequalities. No contact sector is needed for these comparisons.
-/

open MeasureTheory ProbabilityTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar

theorem Over.leg_bound {I J V : Type*} [MeasurableSpace I] [MeasurableSpace J]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {μ τ : Measure I} {η : Measure J} {π : I → J} {κ : Kernel I I}
    {A C : I → V →L[ℝ] V} {X H : J → V →L[ℝ] V}
    (hπ : Measurable π) (hx : Over η τ π A X) (hh : Over η μ π C H)
    (ha : ∀ᵐ i ∂τ, (A i).IsPositive)
    (hle : κ ∘ₘ μ ≤ τ) (he : ∀ᵐ i ∂μ, ∀ᵐ j ∂κ i, π j = π i)
    (hcond : ∀ᵐ i ∂μ, ∀ x : V, ⟪C i x,x⟫ ≤ ∫ j, ⟪A j x,x⟫ ∂κ i) :
    ∀ᵐ u ∂η, ∀ x : V, ⟪H u x,x⟫ ≤ ⟪X u x,x⟫ := by
  have hi := hx.source.mono_measure hle
  apply ae_order hh.target hx.target
  intro x s hs
  rw [(hh.test x).sets s hs,(hx.test x).sets s hs]
  refine le_trans ?_ (integral_mono_measure (Measure.restrict_mono subset_rfl hle)
    (ae_restrict_of_ae (ha.mono fun _ h => h.inner_nonneg_left x)) (hx.test x).source.integrableOn)
  rw [test_integral hi.integrableOn,← average_sets hi hπ he hs,
    ← test_integral (average_integrable hi).integrableOn]
  refine integral_mono_ae (hh.test x).source.integrableOn
    (test_integrable (average_integrable hi) x).integrableOn (ae_restrict_of_ae ?_)
  filter_upwards [hcond,average_test hi] with i h₁ h₂
  exact (h₁ x).trans_eq (h₂ x).symm

namespace Boundary.RegularPair
open Competitor Perturbed Coupling

variable {n k : ℕ} [NeZero n] {w ε : ℝ} {K₀ L₀ K L : ConvexBody (E n)}
  {s t : ℝ} (P : RegularPair w ε K₀ L₀)
  {η : Measure (U n)} {X Y H : U n → CurvatureOp n k}

theorem curvature_first (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1) (hε : 0 < ε)
    (hs : 0 < s) (he : P.K = K+s • unitBall n)
    (ht : 0 < t) (hf : P.L = L+t • unitBall n)
    (hx : Density η (joint P.K) (fun z => curvature K k z.2) X)
    (hy : Density η (joint P.L) (fun z => curvature L k z.2) Y)
    (hh : Density η (joint (Z ε (P.K+P.L))) (fun z => curvature (P.K+P.L) k z.2) H) :
    ∀ᵐ u ∂η, ∀ x : Blade n k,
      (volume.real (Z ε (P.K+P.L) : Set (E n)))⁻¹ * ⟪H u x,x⟫ ≤
        P.alpha / volume.real (P.K : Set (E n)) * ⟪X u x,x⟫ ∧
      (volume.real (Z ε (P.K+P.L) : Set (E n)))⁻¹ * ⟪H u x,x⟫ ≤
        P.alpha / volume.real (P.L : Set (E n)) * ⟪Y u x,x⟫ := by
  obtain ⟨D⟩ := P.decomposition hn hw hε.le
  have hπ := P.label_continuous.measurable
  have ha := (P.alpha_pos hw hε.le).le
  have hA : ∀ᵐ i ∂P.τK, (curvature K k (P.label i).2).IsPositive := by
    apply ae_of_ae_map hπ.aemeasurable (p := fun z => (curvature K k z.2).IsPositive)
    rw [P.map_τK hn]
    apply Measure.ae_smul_measure
    have hi := P.originK
    rw [he] at hi ⊢
    exact curvature_positive_ae_joint hn hs ⟨0,hi⟩ k
  have hB : ∀ᵐ i ∂P.τL, (curvature L k (P.label i).2).IsPositive := by
    apply ae_of_ae_map hπ.aemeasurable (p := fun z => (curvature L k z.2).IsPositive)
    rw [P.map_τL hn]
    apply Measure.ae_smul_measure
    have hi := P.originL
    rw [hf] at hi ⊢
    exact curvature_positive_ae_joint hn ht ⟨0,hi⟩ k
  have hz := hh.pull measurable_fst P.continuous_restore.measurable
    (inv_nonneg.mpr measureReal_nonneg) (P.map_restore hn)
  have hb := P.curvature_sum_bound D hn ⟨by linarith,hw'⟩ hε hs he ht hf k
  have h₁ := Over.leg_bound (measurable_fst.comp hπ)
    (hx.pull measurable_fst hπ (div_nonneg ha measureReal_nonneg) (P.map_τK hn))
    hz hA ((Measure.le_add_left le_rfl).trans D.boundLeft) D.normalSumLeft
    (hb.mono fun _ h x => (h x).1)
  have h₂ := Over.leg_bound (measurable_fst.comp hπ)
    (hy.pull measurable_fst hπ (div_nonneg ha measureReal_nonneg) (P.map_τL hn))
    hz hB ((Measure.le_add_left le_rfl).trans D.boundRight) D.normalSumRight
    (hb.mono fun _ h x => (h x).2.1)
  have test (a : ℝ) (F : CurvatureOp n k) (x : Blade n k) :
      ⟪(a • F) x,x⟫ = a * ⟪F x,x⟫ := real_inner_smul_left (F x) x a
  filter_upwards [h₁,h₂] with u hu hv x
  simpa only [test] using And.intro (hu x) (hv x)

end Boundary.RegularPair
end Dar
