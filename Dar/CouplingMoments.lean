module

public import Dar.CouplingScore

@[expose] public section

/-!
# Recovery of the marginal and moment identities

Testing the score at zero vector coefficient determines the first
marginal and forces the normal defect to vanish. Testing with a scalar
function times a constant vector recovers the vector moments.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

namespace Dar.Coupling
open Competitor

variable {n : ℕ} {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {φ : X → U n × E n} {Λ : Measure X} {π η : Measure (X × X)}
  [IsFiniteMeasure Λ] [IsFiniteMeasure π] [IsFiniteMeasure η]

private theorem recover_component (hc : Continuous φ)
    (h : ∀ (g : C(X,ℝ)) (d : ℝ), (∫ z, score φ g d 0 z ∂π) = ∫ i, g i ∂Λ) :
    Component φ Λ π := by
  constructor
  · apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    rw [integral_map measurable_fst.aemeasurable g.continuous.aestronglyMeasurable]
    simpa [score] using h ⟨g,g.continuous⟩ 0
  · let f (z : X × X) := 1 - ⟪(φ z.1).1.val,(φ z.2).1.val⟫
    have hf : Continuous f := by unfold f; fun_prop
    have h₀ : 0 ≤ f := by
      intro z
      apply sub_nonneg.mpr
      simpa only [mem_sphere_zero_iff_norm.mp (φ z.1).1.property,
        mem_sphere_zero_iff_norm.mp (φ z.2).1.property, one_mul] using
        real_inner_le_norm (φ z.1).1.val (φ z.2).1.val
    have hi : (∫ z, f z ∂π) = 0 := by simpa [f, score] using h 0 1
    have hz := (integral_eq_zero_iff_of_nonneg h₀
      (hf.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact)).mp hi
    filter_upwards [hz] with z hz'
    have he : 1 - ⟪(φ z.1).1.val,(φ z.2).1.val⟫ = 0 := hz'
    apply Subtype.ext
    symm
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    exact sq_eq_zero_iff.mp (by
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp (φ z.1).1.property,
        mem_sphere_zero_iff_norm.mp (φ z.2).1.property]
      linarith only [he])

private noncomputable def vectorTest (g : C(X,ℝ)) (u : E n) : C(X,E n) :=
  ⟨fun x => g x • u, g.continuous.smul continuous_const⟩

private theorem source_integrable (hc : Continuous φ) (g : C(X,ℝ)) (Λ : Measure X)
    [IsFiniteMeasure Λ] : Integrable (fun x => g x • (φ x).2) Λ :=
  (g.continuous.smul hc.snd).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

private theorem pair_integrable (hc : Continuous φ) (g : C(X,ℝ)) (π : Measure (X × X))
    [IsFiniteMeasure π] : Integrable (fun z => g z.1 • (φ z.2).2) π :=
  ((g.continuous.comp continuous_fst).smul (hc.snd.comp continuous_snd)).integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact

private theorem recover_single (hc : Continuous φ) (h : Single φ Λ π) (g : C(X,ℝ)) :
    (∫ z, g z.1 • (φ z.2).2 ∂π) = ∫ x, g x • (φ x).2 ∂Λ := by
  refine ext_inner_left ℝ fun u => ?_
  rw [← integral_inner (pair_integrable hc g π), ← integral_inner (source_integrable hc g Λ)]
  simpa [vectorTest, score, real_inner_smul_left, real_inner_smul_right] using
    h 0 0 (vectorTest g u)

private theorem recover_double (hc : Continuous φ) (h : Double φ Λ π η) (g : C(X,ℝ)) :
    (∫ z, g z.1 • (φ z.2).2 ∂π) + (∫ z, g z.1 • (φ z.2).2 ∂η) =
      ∫ x, g x • (φ x).2 ∂Λ := by
  refine ext_inner_left ℝ fun u => ?_
  rw [inner_add_right, ← integral_inner (pair_integrable hc g π),
    ← integral_inner (pair_integrable hc g η), ← integral_inner (source_integrable hc g Λ)]
  simpa [vectorTest, score, real_inner_smul_left, real_inner_smul_right] using
    h 0 0 0 0 (vectorTest g u)

variable {ΛK ΛL ΛD τK τL : Measure X} {πK πL πDK πDL : Measure (X × X)}
  [IsFiniteMeasure ΛK] [IsFiniteMeasure ΛL] [IsFiniteMeasure ΛD]
  [IsFiniteMeasure πK] [IsFiniteMeasure πL] [IsFiniteMeasure πDK] [IsFiniteMeasure πDL]

/-- The score identities contain all the constraints on a plan. -/
theorem plan_of_scores (hφ : Continuous φ)
    (hK : Single φ ΛK πK) (hL : Single φ ΛL πL) (hD : Double φ ΛD πDK πDL)
    (hbK : πK.map Prod.snd + πDK.map Prod.snd ≤ τK)
    (hbL : πL.map Prod.snd + πDL.map Prod.snd ≤ τL) :
    Plan φ ΛK ΛL ΛD τK τL πK πL πDK πDL := by
  refine ⟨recover_component hφ ?_, recover_component hφ ?_, recover_component hφ ?_,
    recover_component hφ ?_, hbK, hbL, recover_single hφ hK, recover_single hφ hL,
    recover_double hφ hD⟩
  · intro g d
    simpa using hK g d 0
  · intro g d
    simpa using hL g d 0
  · intro g d
    simpa [score] using hD g 0 d 0 0
  · intro g d
    simpa [score] using hD 0 g 0 d 0

end Dar.Coupling
