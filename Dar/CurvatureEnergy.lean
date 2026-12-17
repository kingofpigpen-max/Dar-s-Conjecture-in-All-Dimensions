module

public import Dar.CurvatureComparison
public import Dar.PositionSupports
public import Dar.NormalBounded

@[expose] public section

/-!
# Energy of a variable form on a regular level

The contact comparison passes from constant exterior vectors on
Borel sets to bounded measurable fields. Both the field and the
weight are evaluated at the normal, while curvature is evaluated at
the boundary point.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Boundary.RegularPair
open Competitor Perturbed

variable {n k : ℕ} [NeZero n] {w ε b : ℝ} {K₀ L₀ A B : ConvexBody (E n)}
  {s t γ : ℝ} {o : E n} {S : Set (U n)} {ω : U n → Blade n k}
  {P : RegularPair w ε K₀ L₀}

noncomputable def levelGap (P : RegularPair w ε K₀ L₀) (o : E n) (γ : ℝ) (u : U n) :=
  h (-o +ᵥ P.K) u - (1+γ)*h (-o +ᵥ P.C) u

theorem continuous_levelGap (P : RegularPair w ε K₀ L₀) (o : E n) (γ : ℝ) :
    Continuous (P.levelGap o γ) :=
  (Convex.continuous_innerSupportFun_sphere _).sub
    (continuous_const.mul (Convex.continuous_innerSupportFun_sphere _))

theorem levelGap_pos {u : U n} : 0 < P.levelGap o γ u ↔ u ∈ P.level o γ :=
  sub_pos

theorem level_open (P : RegularPair w ε K₀ L₀) (o : E n) (γ : ℝ) :
    IsOpen (P.level o γ) := by
  rw [show P.level o γ = (P.levelGap o γ) ⁻¹' Ioi 0 from
    Set.ext (fun _ => levelGap_pos.symm)]
  exact isOpen_Ioi.preimage (P.continuous_levelGap o γ)

theorem Dominates.weighted (h : P.Dominates b A B k) (hn : 2 ≤ n)
    (hs : 0 < s) (he : P.K = A+s • unitBall n) (ht : 0 < t) (hf : P.L = B+t • unitBall n)
    (hS : MeasurableSet S) {q : U n → ℝ}
    (hq : StronglyMeasurable (S.domRestrict q)) (hq' : ∃ a : ℝ, ∀ u ∈ S, ‖q u‖ ≤ a)
    (hq₀ : ∀ u ∈ S, 0 ≤ q u) (hω : StronglyMeasurable (S.domRestrict ω))
    (hω' : ∃ a : ℝ, ∀ u ∈ S, ‖ω u‖ ≤ a) :
    b * (∫ z in Prod.fst ⁻¹' S, q z.1 * ⟪curvature B k z.2 (ω z.1),ω z.1⟫ ∂P.interiorArea) ≤
      ∫ z in Prod.fst ⁻¹' S, q z.1 * ⟪curvature A k z.2 (ω z.1),ω z.1⟫ ∂joint P.K := by
  let : Nonempty (U n × E n) := P.nonemptyIndex.map P.label
  have := joint_finite hn ⟨0,P.originK⟩
  have := joint_finite hn ⟨0,P.originL⟩
  have := isFiniteMeasure_of_le _ P.interiorArea_le
  have ha : Integrable (fun z => curvature A k z.2) (joint P.K) := by
    have hi := P.originK
    rw [he] at hi ⊢
    exact integrable_curvature_joint hn hs ⟨0,hi⟩ k
  have hb : Integrable (fun z => curvature B k z.2) (joint P.L) := by
    have hi := P.originL
    rw [hf] at hi ⊢
    exact integrable_curvature_joint hn ht ⟨0,hi⟩ k
  exact Over.bounded_test (V := Blade n k) measurable_fst ha (hb.mono_measure P.interiorArea_le)
    h hS hq hq' hq₀ hω hω'

theorem Dominates.energy (h : P.Dominates b A B k) (hn : 2 ≤ n)
    (hs : 0 < s) (he : P.K = A+s • unitBall n) (ht : 0 < t) (hf : P.L = B+t • unitBall n)
    (hS : MeasurableSet S) (hsub : S ⊆ P.level o γ)
    (hω : StronglyMeasurable (S.domRestrict ω)) (hω' : ∃ a : ℝ, ∀ u ∈ S, ‖ω u‖ ≤ a) :
    b * (∫ z in Prod.fst ⁻¹' S, (P.levelGap o γ z.1)^(k+1) *
      ⟪curvature B k z.2 (ω z.1),ω z.1⟫ ∂P.interiorArea) ≤
      ∫ z in Prod.fst ⁻¹' S, (P.levelGap o γ z.1)^(k+1) *
        ⟪curvature A k z.2 (ω z.1),ω z.1⟫ ∂joint P.K := by
  have hc : Continuous (fun u => (P.levelGap o γ u)^(k+1)) :=
    (P.continuous_levelGap o γ).pow _
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact h.weighted hn hs he ht hf hS (q := fun u => (P.levelGap o γ u)^(k+1))
    (hc.stronglyMeasurable.comp_measurable measurable_subtype_coe)
    ⟨M,fun u _ => hM u (mem_univ _)⟩
    (fun _ hu => pow_nonneg (levelGap_pos.mpr (hsub hu)).le _) hω hω'

theorem Dominates.compact_energy (h : P.Dominates b A B k) (hn : 2 ≤ n)
    (hs : 0 < s) (he : P.K = A+s • unitBall n) (ht : 0 < t) (hf : P.L = B+t • unitBall n)
    (hS : IsCompact S) (hsub : S ⊆ P.level o γ) (hω : ContinuousOn ω S) :
    b * (∫ z in Prod.fst ⁻¹' S, (P.levelGap o γ z.1)^(k+1) *
      ⟪curvature B k z.2 (ω z.1),ω z.1⟫ ∂P.interiorArea) ≤
      ∫ z in Prod.fst ⁻¹' S, (P.levelGap o γ z.1)^(k+1) *
        ⟪curvature A k z.2 (ω z.1),ω z.1⟫ ∂joint P.K :=
  h.energy hn hs he ht hf hS.measurableSet hsub
    (continuousOn_iff_continuous_domRestrict.mp hω).stronglyMeasurable
    (hS.exists_bound_of_continuousOn hω)

end Dar.Boundary.RegularPair
