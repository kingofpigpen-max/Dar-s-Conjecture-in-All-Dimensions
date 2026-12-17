module

public import Dar.CouplingBody

@[expose] public section

/-!
# Supporting faces of the conditional measures

The domination of the two target marginals localizes each conditional
measure to the normal bundle of its summand. The equality of the
normals then localizes it to one face. The conditional mean belongs
to the same face.
-/

open MeasureTheory ProbabilityTheory Set ConvexBody
open scoped RealInnerProductSpace

namespace Dar.Boundary.RegularPair
open Competitor Perturbed Coupling

variable {n : ℕ} [NeZero n] {K₀ L₀ : ConvexBody (E n)} {w ε : ℝ}
  (P : RegularPair w ε K₀ L₀)

theorem source_left (hn : 2 ≤ n) :
    ∀ᵐ i ∂P.ΛK, P.label i ∈ bundle P.C ∧ P.label i ∈ bundle P.K := by
  apply ae_of_ae_map P.label_continuous.measurable.aemeasurable (p :=
    fun z => z ∈ bundle P.C ∧ z ∈ bundle P.K)
  rw [P.map_ΛK hn]
  exact Measure.ae_smul_measure (P.contact_left_bundle hn) _

theorem source_right (hn : 2 ≤ n) :
    ∀ᵐ i ∂P.ΛL, P.label i ∈ bundle P.C ∧ P.label i ∈ bundle P.L := by
  apply ae_of_ae_map P.label_continuous.measurable.aemeasurable (p :=
    fun z => z ∈ bundle P.C ∧ z ∈ bundle P.L)
  rw [P.map_ΛL hn]
  exact Measure.ae_smul_measure (P.contact_right_bundle hn) _

theorem source_sum (hn : 2 ≤ n) :
    ∀ᵐ i ∂P.ΛD, P.label i ∈ bundle (P.K+P.L) ∧
      ((P.label i).1,(P.label i).2 + σ ε (P.K+P.L) • (P.label i).1.val) ∈
        bundle (Z ε (P.K+P.L)) := by
  apply ae_of_ae_map P.label_continuous.measurable.aemeasurable (p := fun z =>
    z ∈ bundle (P.K+P.L) ∧ (z.1,z.2 + σ ε (P.K+P.L) • z.1.val) ∈ bundle (Z ε (P.K+P.L)))
  rw [P.map_ΛD hn]
  exact Measure.ae_smul_measure (P.sum_bundle hn) _

theorem target_left (hn : 2 ≤ n) : ∀ᵐ i ∂P.τK, P.label i ∈ bundle P.K := by
  apply ae_of_ae_map P.label_continuous.measurable.aemeasurable (p := fun z => z ∈ bundle P.K)
  rw [P.map_τK hn]
  exact Measure.ae_smul_measure (joint_bundle hn ⟨0,P.originK⟩) _

theorem target_right (hn : 2 ≤ n) : ∀ᵐ i ∂P.τL, P.label i ∈ bundle P.L := by
  apply ae_of_ae_map P.label_continuous.measurable.aemeasurable (p := fun z => z ∈ bundle P.L)
  rw [P.map_τL hn]
  exact Measure.ae_smul_measure (joint_bundle hn ⟨0,P.originL⟩) _

private theorem conditional_face {Λ τ : Measure P.Index} {κ : Kernel P.Index P.Index}
    {K : ConvexBody (E n)} (hτ : ∀ᵐ i ∂τ, P.label i ∈ bundle K)
    (hm : κ ∘ₘ Λ ≤ τ)
    (hn : ∀ᵐ i ∂Λ, ∀ᵐ j ∂κ i, (P.label j).1 = (P.label i).1) :
    ∀ᵐ i ∂Λ, ∀ᵐ j ∂κ i, ((P.label i).1,(P.label j).2) ∈ bundle K := by
  filter_upwards [Measure.ae_ae_of_ae_comp (ae_mono hm hτ), hn] with i hi hi'
  filter_upwards [hi, hi'] with j hj hj'
  rw [←hj']
  exact hj

private theorem mean_face {μ : Measure P.Index} [IsProbabilityMeasure μ]
    {K : ConvexBody (E n)} {u : U n} (hμ : ∀ᵐ i ∂μ, (u,(P.label i).2) ∈ bundle K) :
    (u,∫ i, (P.label i).2 ∂μ) ∈ bundle K := by
  have hi : Integrable (fun i => (P.label i).2) μ :=
    P.label_continuous.snd.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  refine ⟨K.convex.integral_mem K.isClosed (hμ.mono fun _ hi => hi.1) hi, ?_⟩
  change ⟪∫ i, (P.label i).2 ∂μ, u.val⟫ = h K u
  rw [real_inner_comm, ←integral_inner hi]
  apply integral_eq_const
  filter_upwards [hμ] with i h
  rw [real_inner_comm]
  exact h.2

variable (D : Decomposition P.label P.ΛK P.ΛL P.ΛD P.τK P.τL)

theorem left_face (hn : 2 ≤ n) :
    ∀ᵐ i ∂P.ΛK, ∀ᵐ j ∂D.left i, ((P.label i).1,(P.label j).2) ∈ bundle P.K :=
  P.conditional_face (P.target_left hn) ((Measure.le_add_right le_rfl).trans D.boundLeft)
    D.normalLeft

theorem right_face (hn : 2 ≤ n) :
    ∀ᵐ i ∂P.ΛL, ∀ᵐ j ∂D.right i, ((P.label i).1,(P.label j).2) ∈ bundle P.L :=
  P.conditional_face (P.target_right hn) ((Measure.le_add_right le_rfl).trans D.boundRight)
    D.normalRight

theorem sum_left_face (hn : 2 ≤ n) :
    ∀ᵐ i ∂P.ΛD, ∀ᵐ j ∂D.sumLeft i, ((P.label i).1,(P.label j).2) ∈ bundle P.K :=
  P.conditional_face (P.target_left hn) ((Measure.le_add_left le_rfl).trans D.boundLeft)
    D.normalSumLeft

theorem sum_right_face (hn : 2 ≤ n) :
    ∀ᵐ i ∂P.ΛD, ∀ᵐ j ∂D.sumRight i, ((P.label i).1,(P.label j).2) ∈ bundle P.L :=
  P.conditional_face (P.target_right hn) ((Measure.le_add_left le_rfl).trans D.boundRight)
    D.normalSumRight

/-- The two conditional means split a point of the sum face into
points of the two corresponding summand faces. -/
theorem sum_means (hn : 2 ≤ n) :
    ∀ᵐ i ∂P.ΛD,
      ((P.label i).1,∫ j, (P.label j).2 ∂D.sumLeft i) ∈ bundle P.K ∧
      ((P.label i).1,∫ j, (P.label j).2 ∂D.sumRight i) ∈ bundle P.L ∧
      (∫ j, (P.label j).2 ∂D.sumLeft i) + (∫ j, (P.label j).2 ∂D.sumRight i) =
        (P.label i).2 := by
  filter_upwards [P.sum_left_face D hn, P.sum_right_face D hn, D.meanSum] with i hk hl he
  exact ⟨P.mean_face hk, P.mean_face hl, he⟩

end Dar.Boundary.RegularPair
