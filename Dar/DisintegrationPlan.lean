module

public import Dar.CouplingData
public import Dar.DisintegrationTests
public import Mathlib.Probability.Kernel.Disintegration.Integral

@[expose] public section

/-!
# Disintegration of the boundary measures

The four components of the coupling give probability kernels from the
two contact measures and from the common sum measure. Disintegration
preserves the normal constraint. Testing the conditional means against
continuous functions gives the barycenter identities.
-/

open MeasureTheory ProbabilityTheory

namespace Dar.Coupling
open Competitor

variable {n : ℕ} {X : Type} [MetricSpace X] [MeasurableSpace X]

/-- The four probability kernels in the boundary decomposition. The
two kernels with source ΛD satisfy a single barycenter identity. -/
structure Decomposition (φ : X → U n × E n) (ΛK ΛL ΛD τK τL : Measure X) where
  left : Kernel X X
  right : Kernel X X
  sumLeft : Kernel X X
  sumRight : Kernel X X
  markovLeft : IsMarkovKernel left
  markovRight : IsMarkovKernel right
  markovSumLeft : IsMarkovKernel sumLeft
  markovSumRight : IsMarkovKernel sumRight
  boundLeft : left ∘ₘ ΛK + sumLeft ∘ₘ ΛD ≤ τK
  boundRight : right ∘ₘ ΛL + sumRight ∘ₘ ΛD ≤ τL
  normalLeft : ∀ᵐ x ∂ΛK, ∀ᵐ y ∂left x, (φ y).1 = (φ x).1
  normalRight : ∀ᵐ x ∂ΛL, ∀ᵐ y ∂right x, (φ y).1 = (φ x).1
  normalSumLeft : ∀ᵐ x ∂ΛD, ∀ᵐ y ∂sumLeft x, (φ y).1 = (φ x).1
  normalSumRight : ∀ᵐ x ∂ΛD, ∀ᵐ y ∂sumRight x, (φ y).1 = (φ x).1
  meanLeft : ∀ᵐ x ∂ΛK, (∫ y, (φ y).2 ∂left x) = (φ x).2
  meanRight : ∀ᵐ x ∂ΛL, (∫ y, (φ y).2 ∂right x) = (φ x).2
  meanSum : ∀ᵐ x ∂ΛD, (∫ y, (φ y).2 ∂sumLeft x) + (∫ y, (φ y).2 ∂sumRight x) = (φ x).2

attribute [instance] Decomposition.markovLeft Decomposition.markovRight
  Decomposition.markovSumLeft Decomposition.markovSumRight

variable [BorelSpace X] [CompactSpace X] [Nonempty X]
  {φ : X → U n × E n} {Λ : Measure X} {π ρ : Measure (X × X)}
  [IsFiniteMeasure π] [IsFiniteMeasure ρ]

theorem Component.integrated (p : Component φ Λ π) :
    π.condKernel ∘ₘ Λ = π.map Prod.snd := by
  have hfst : π.fst = Λ := p.fst
  rw [←hfst, ←Measure.snd_compProd, π.disintegrate]
  rfl

theorem Component.normal (p : Component φ Λ π) :
    ∀ᵐ x ∂Λ, ∀ᵐ y ∂π.condKernel x, (φ y).1 = (φ x).1 := by
  have hfst : π.fst = Λ := p.fst
  rw [←hfst]
  apply Measure.ae_ae_of_ae_compProd (p := fun z => (φ z.2).1 = (φ z.1).1)
  rw [π.disintegrate]
  exact p.normals

omit [Nonempty X] in
private theorem Component.int_pos (p : Component φ Λ π) (hc : Continuous φ) :
    Integrable (fun x => (φ x).2) Λ := by
  have hfst : π.fst = Λ := p.fst
  rw [←hfst]
  exact hc.snd.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

private theorem Component.int_mean (p : Component φ Λ π) (hc : Continuous φ) :
    Integrable (fun x => ∫ y, (φ y).2 ∂π.condKernel x) Λ := by
  have hfst : π.fst = Λ := p.fst
  rw [←hfst]
  have h : Integrable (fun z : X × X => (φ z.2).2) π :=
    (hc.snd.comp continuous_snd).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  exact h.integral_condKernel

private theorem Component.test (p : Component φ Λ π) (hc : Continuous φ) (g : C(X,ℝ)) :
    (∫ x, g x • (∫ y, (φ y).2 ∂π.condKernel x) ∂Λ) = ∫ z, g z.1 • (φ z.2).2 ∂π := by
  have hfst : π.fst = Λ := p.fst
  have h : Integrable (fun z : X × X => g z.1 • (φ z.2).2) π :=
    ((g.continuous.comp continuous_fst).smul (hc.snd.comp continuous_snd)).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  rw [←hfst, ←Measure.integral_condKernel h]
  simp only [integral_smul]

theorem Component.mean (p : Component φ Λ π) (hc : Continuous φ)
    (h : ∀ g : C(X,ℝ), (∫ z, g z.1 • (φ z.2).2 ∂π) = ∫ x, g x • (φ x).2 ∂Λ) :
    ∀ᵐ x ∂Λ, (∫ y, (φ y).2 ∂π.condKernel x) = (φ x).2 := by
  exact ae_eq_of_test (p.int_mean hc) (p.int_pos hc) fun g => (p.test hc g).trans (h g)

theorem Component.mean_add (p : Component φ Λ π) (q : Component φ Λ ρ) (hc : Continuous φ)
    (h : ∀ g : C(X,ℝ), (∫ z, g z.1 • (φ z.2).2 ∂π) +
      (∫ z, g z.1 • (φ z.2).2 ∂ρ) = ∫ x, g x • (φ x).2 ∂Λ) :
    ∀ᵐ x ∂Λ, (∫ y, (φ y).2 ∂π.condKernel x) + (∫ y, (φ y).2 ∂ρ.condKernel x) = (φ x).2 := by
  refine ae_eq_of_test ((p.int_mean hc).add (q.int_mean hc)) (p.int_pos hc) ?_
  intro g
  simp only [smul_add]
  rw [integral_add (integrable_test (p.int_mean hc) g) (integrable_test (q.int_mean hc) g),
    p.test hc, q.test hc, h]

variable {ΛK ΛL ΛD τK τL : Measure X} {πK πL πDK πDL : Measure (X × X)}
  [IsFiniteMeasure πK] [IsFiniteMeasure πL] [IsFiniteMeasure πDK] [IsFiniteMeasure πDL]

/-- Disintegrate the four joint measures in a plan. The integrated
kernels are the second marginals of the corresponding measures. -/
noncomputable def Plan.disintegrate (p : Plan φ ΛK ΛL ΛD τK τL πK πL πDK πDL)
    (hc : Continuous φ) : Decomposition φ ΛK ΛL ΛD τK τL where
  left := πK.condKernel
  right := πL.condKernel
  sumLeft := πDK.condKernel
  sumRight := πDL.condKernel
  markovLeft := inferInstance
  markovRight := inferInstance
  markovSumLeft := inferInstance
  markovSumRight := inferInstance
  boundLeft := by rw [p.left.integrated, p.sumLeft.integrated]; exact p.boundLeft
  boundRight := by rw [p.right.integrated, p.sumRight.integrated]; exact p.boundRight
  normalLeft := p.left.normal
  normalRight := p.right.normal
  normalSumLeft := p.sumLeft.normal
  normalSumRight := p.sumRight.normal
  meanLeft := p.left.mean hc p.meanLeft
  meanRight := p.right.mean hc p.meanRight
  meanSum := p.sumLeft.mean_add p.sumRight hc p.meanSum

/-- Existence form, suitable for a plan produced by separation. -/
theorem exists_decomposition (hc : Continuous φ)
    (hp : ∃ πK πL πDK πDL : Measure (X × X), IsFiniteMeasure πK ∧ IsFiniteMeasure πL ∧
      IsFiniteMeasure πDK ∧ IsFiniteMeasure πDL ∧ Plan φ ΛK ΛL ΛD τK τL πK πL πDK πDL) :
    Nonempty (Decomposition φ ΛK ΛL ΛD τK τL) := by
  obtain ⟨_, _, _, _, _, _, _, _, p⟩ := hp
  exact ⟨p.disintegrate hc⟩

end Dar.Coupling
