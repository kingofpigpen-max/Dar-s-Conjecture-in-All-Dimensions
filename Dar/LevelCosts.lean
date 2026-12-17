module

public import Dar.LevelEnergy
public import Dar.CompactInfimum

@[expose] public section

/-!
# Infima of local integrals on the normal sphere

Use a representative on the open level, but integrate on a compact
subset. A bounded representative gives a common finite upper bound
on all such integrals. At every compact set the curvature comparison
holds before taking any infimum.
-/

open MeasureTheory Set ConvexBody Filter Topology TopologicalSpace
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Dar.Boundary.RegularPair
open Competitor Perturbed Vanishing

variable {n k : ℕ} [NeZero n] {w ε b : ℝ} {K₀ L₀ A B : ConvexBody (E n)}
  {s t γ : ℝ} {o : E n} {P : RegularPair w ε K₀ L₀}

abbrev Piece (P : RegularPair w ε K₀ L₀) (o : E n) (γ : ℝ) :=
  {S : Set (U n) // IsCompact S ∧ S ⊆ P.level o γ}

abbrev LevelGroup (P : RegularPair w ε K₀ L₀) (o : E n) (γ : ℝ) (k : ℕ) :=
  (singular (U n)).group k (P.level o γ)

structure Fields (P : RegularPair w ε K₀ L₀) (o : E n) (γ : ℝ) (k : ℕ) where
  reps : Module.Dual ℝ (P.LevelGroup o γ k) → Set (U n → Blade n k)
  exists_rep : ∀ φ, (reps φ).Nonempty
  cont : ∀ φ, ∀ ω ∈ reps φ, ContinuousOn ω (P.level o γ)

namespace Fields

variable (F : P.Fields o γ k)

noncomputable def costs (A B : ConvexBody (E n)) :
    CompactCosts (P.LevelGroup o γ k) (P.Piece o γ) (U n → Blade n k) where
  fields := F.reps
  exists_field := F.exists_rep
  K S := P.localEnergy o γ A (joint P.K) S.val
  L S := P.localEnergy o γ B P.interiorArea S.val

theorem estimates (hn : 2 ≤ n) (hs : 0 < s) (he : P.K = A+s • unitBall n)
    (ht : 0 < t) (hf : P.L = B+t • unitBall n)
    (hb : 1 < b) (hd : P.Dominates b A B k) (hγ : 0 < γ)
    (hp : (F.costs A B).PeriodBound) (hm : (F.costs A B).LocalBound (1+γ) (n-1-k)) :
    (F.costs A B).energies.Estimates (1+γ) b (n-1-k) := by
  apply CompactCosts.estimates hp hm (by positivity)
  intro S φ ω hω
  have hc := (F.cont φ ω hω).mono S.property.2
  dsimp only [costs,localEnergy]
  rw [← ENNReal.ofReal_mul (zero_le_one.trans hb.le)]
  exact ENNReal.ofReal_le_ofReal
    (hd.compact_energy hn hs he ht hf S.property.1 S.property.2 hc)

theorem finite_of_bounded (hn : 2 ≤ n) (hs : 0 < s) (he : P.K = A+s • unitBall n)
    (B : ConvexBody (E n)) {φ : Module.Dual ℝ (P.LevelGroup o γ k)}
    {ω : U n → Blade n k} (hω : ω ∈ F.reps φ) {R : ℝ}
    (hr : ∀ u ∈ P.level o γ, ‖ω u‖ ≤ R) : (F.costs A B).energies.HasTest φ := by
  have := joint_finite hn ⟨0,P.originK⟩
  obtain ⟨C,hC⟩ := curvature_bound n k hs
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((P.continuous_levelGap o γ).pow (k+1)).continuousOn
  let q := |M| * (|C| * |R| * |R|)
  have hq : 0 ≤ q := by unfold q; positivity
  apply (F.costs A B).finite_test hω
    (ENNReal.ofReal_lt_top (r := q * (joint P.K).real univ))
  intro S
  let g := fun z : U n × E n => P.levelGap o γ z.1 ^ (k+1) *
    ⟪curvature A k z.2 (ω z.1),ω z.1⟫
  have hb : ∀ᵐ z ∂(joint P.K).restrict (Prod.fst ⁻¹' S.val), ‖g z‖ ≤ q := by
    filter_upwards [ae_restrict_mem (measurable_fst S.property.1.measurableSet),
      ae_restrict_of_ae (joint_bundle hn ⟨0,P.originK⟩)] with z hz hm
    have hR := (hr z.1 (S.property.2 hz)).trans (le_abs_self _)
    rw [he] at hm
    have hc := (hC A z hm).trans (le_abs_self _)
    rw [show g z = _ from rfl,norm_mul]
    apply mul_le_mul ((hM z.1 (mem_univ _)).trans (le_abs_self _)) _ (norm_nonneg _) (abs_nonneg _)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul
      (((curvature A k z.2).le_opNorm_of_le hR).trans (by gcongr))
      hR (norm_nonneg _) (by positivity))
  apply ENNReal.ofReal_le_ofReal
  refine (le_abs_self _).trans ((norm_integral_le_of_norm_le_const hb).trans ?_)
  rw [measureReal_restrict_apply MeasurableSet.univ]
  exact mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) hq

end Fields
end Dar.Boundary.RegularPair
