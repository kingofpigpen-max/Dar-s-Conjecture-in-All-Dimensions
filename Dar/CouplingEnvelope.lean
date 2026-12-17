module

public import Dar.CouplingData
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

@[expose] public section

/-!
# A sublinear functional for two sources with a common target

At each target point take the least nonnegative majorant of both
families of costs. Its integral is sublinear. A linear functional
dominated by this integral will represent a pair of positive joint
measures with a bound on their combined target marginal.
-/

open MeasureTheory Set
open scoped CompactlySupported

namespace Dar.Coupling

variable {X : Type}

/-- The least nonnegative upper bound on two families. -/
noncomputable def envelope (f g : X → ℝ) : ℝ :=
  max 0 (max (sSup (f '' univ)) (sSup (g '' univ)))

theorem envelope_nonneg (f g : X → ℝ) : 0 ≤ envelope f g := le_max_left _ _

variable [MetricSpace X] [CompactSpace X]

theorem le_envelope_left {f : X → ℝ} (hf : Continuous f) (g : X → ℝ) (x : X) :
    f x ≤ envelope f g :=
  (le_csSup (isCompact_univ.image hf).bddAbove (mem_image_of_mem f (mem_univ x))).trans
    ((le_max_left _ _).trans (le_max_right _ _))

theorem le_envelope_right (f : X → ℝ) {g : X → ℝ} (hg : Continuous g) (x : X) :
    g x ≤ envelope f g :=
  (le_csSup (isCompact_univ.image hg).bddAbove (mem_image_of_mem g (mem_univ x))).trans
    ((le_max_right _ _).trans (le_max_right _ _))

omit [MetricSpace X] [CompactSpace X] in
theorem envelope_le [Nonempty X] {f g : X → ℝ} {a : ℝ} (ha : 0 ≤ a) (hf : ∀ x, f x ≤ a)
    (hg : ∀ x, g x ≤ a) : envelope f g ≤ a := by
  refine max_le ha (max_le (csSup_le (univ_nonempty.image f) ?_)
    (csSup_le (univ_nonempty.image g) ?_))
  · rintro _ ⟨x,_,rfl⟩
    exact hf x
  · rintro _ ⟨x,_,rfl⟩
    exact hg x

theorem continuous_envelope {Y : Type} [TopologicalSpace Y] {f g : Y → X → ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    Continuous (fun y => envelope (f y) (g y)) :=
  continuous_const.max ((isCompact_univ.continuous_sSup hf).max
    (isCompact_univ.continuous_sSup hg))

/-- A pair of scalar costs on source and target. -/
abbrev Pair (X : Type) [TopologicalSpace X] :=
  C_c(X × X, ℝ) × C_c(X × X, ℝ)

noncomputable def cap (f : Pair X) (x : X) : ℝ :=
  envelope (fun i => f.1 (i,x)) (fun i => f.2 (i,x))

theorem continuous_cap (f : Pair X) : Continuous (cap f) :=
  continuous_envelope (f.1.continuous.comp continuous_swap) (f.2.continuous.comp continuous_swap)

theorem cap_left (f : Pair X) (i x : X) : f.1 (i,x) ≤ cap f x :=
  le_envelope_left (f.1.continuous.comp (continuous_id.prodMk continuous_const)) _ i

theorem cap_right (f : Pair X) (i x : X) : f.2 (i,x) ≤ cap f x :=
  le_envelope_right _ (f.2.continuous.comp (continuous_id.prodMk continuous_const)) i

private theorem cap_smul [Nonempty X] {c : ℝ} (hc : 0 < c) (f : Pair X) (x : X) :
    cap (c • f) x = c * cap f x := by
  apply le_antisymm
  · refine envelope_le (mul_nonneg hc.le (envelope_nonneg _ _)) ?_ ?_
    · exact fun i => mul_le_mul_of_nonneg_left (cap_left f i x) hc.le
    · exact fun i => mul_le_mul_of_nonneg_left (cap_right f i x) hc.le
  · rw [← le_div_iff₀' hc]
    refine envelope_le (div_nonneg (envelope_nonneg _ _) hc.le) ?_ ?_
    · exact fun i => (le_div_iff₀' hc).mpr (cap_left (c • f) i x)
    · exact fun i => (le_div_iff₀' hc).mpr (cap_right (c • f) i x)

variable [MeasurableSpace X] [BorelSpace X] (τ : Measure X) [IsFiniteMeasure τ]

theorem integrable {Y : Type} [NormedAddCommGroup Y] {f : X → Y} (hf : Continuous f) :
    Integrable f τ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

noncomputable def upper (f : Pair X) : ℝ := ∫ x, cap f x ∂τ

variable [Nonempty X]

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure τ] in
theorem upper_nonpos (f : Pair X) (hf : f ≤ 0) : upper τ f = 0 := by
  have he (x : X) : cap f x = 0 :=
    le_antisymm (envelope_le le_rfl (fun i => hf.1 (i,x)) (fun i => hf.2 (i,x)))
      (envelope_nonneg _ _)
  simp [upper,he]

omit [CompactSpace X] [BorelSpace X] [IsFiniteMeasure τ] in
theorem upper_zero : upper τ 0 = 0 := upper_nonpos τ _ le_rfl

omit [BorelSpace X] [IsFiniteMeasure τ] in
theorem upper_smul (c : ℝ) (hc : 0 < c) (f : Pair X) :
    upper τ (c • f) = c * upper τ f := by
  simp only [upper,cap_smul hc,integral_const_mul]

theorem upper_add (f g : Pair X) : upper τ (f+g) ≤ upper τ f + upper τ g := by
  have hf := integrable τ (continuous_cap f)
  have hg := integrable τ (continuous_cap g)
  unfold upper
  rw [← integral_add hf hg]
  apply integral_mono (integrable τ (continuous_cap _)) (hf.add hg)
  intro x
  exact envelope_le (add_nonneg (envelope_nonneg _ _) (envelope_nonneg _ _))
    (fun i => add_le_add (cap_left f i x) (cap_left g i x))
    (fun i => add_le_add (cap_right f i x) (cap_right g i x))

end Dar.Coupling
