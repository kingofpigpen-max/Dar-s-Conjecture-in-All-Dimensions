module

public import Dar.Bodies
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# Vanishing between two levels of the support functions

This file formalizes the deduction in Appendix K of Lemma 6.2. Energies
take values in the extended nonnegative reals. The comparison on compact
subsets passes first to the limit of the forms and then to an exhaustion.
The existence of a finite test, the bounds on periods, the monotonicity
theorem and the local comparison of forms are analytic inputs.

Homology is parametrized by real vector spaces and the maps of inclusions.
The model uses the real algebraic dual for cohomology. Identifying smooth
closed forms with classes in that dual is part of the geometric input.
There is no finite-dimensionality hypothesis.
-/

open Set Filter Topology
open scoped ENNReal

namespace Dar.Vanishing

/-! ## Energy comparison on a regularized pair -/

/-- At a fixed index of the exhaustion, the approximating energies converge
on K and on the part of ∂L inside K. Their eventual comparison follows
from the curvature measure bound of Appendix J. -/
def LocalComparison (b : ℝ) (x y : ℝ≥0∞) : Prop :=
  ∃ u v : ℕ → ℝ≥0∞, Tendsto u atTop (𝓝 x) ∧ Tendsto v atTop (𝓝 y) ∧
    ∀ᶠ j in atTop, ENNReal.ofReal b * v j ≤ u j

/-- The limiting local energies tend to the full energies on exhaustion. -/
def Exhaustion (b : ℝ) (x y : ℝ≥0∞) : Prop :=
  ∃ u v : ℕ → ℝ≥0∞, Tendsto u atTop (𝓝 x) ∧ Tendsto v atTop (𝓝 y) ∧
    ∀ i, LocalComparison b (u i) (v i)

theorem LocalComparison.bound {b : ℝ} {x y : ℝ≥0∞} (h : LocalComparison b x y) :
    ENNReal.ofReal b * y ≤ x := by
  obtain ⟨u, v, hu, hv, hle⟩ := h
  exact le_of_tendsto_of_tendsto
    (ENNReal.Tendsto.const_mul hv (Or.inr ENNReal.ofReal_ne_top)) hu hle

theorem Exhaustion.bound {b : ℝ} {x y : ℝ≥0∞} (h : Exhaustion b x y) :
    ENNReal.ofReal b * y ≤ x := by
  obtain ⟨u, v, hu, hv, hloc⟩ := h
  exact le_of_tendsto_of_tendsto
    (ENNReal.Tendsto.const_mul hv (Or.inr ENNReal.ofReal_ne_top)) hu
    (Eventually.of_forall fun i => (hloc i).bound)

/-- The sets of energies of admissible representatives of each class.
The L energy integrates only over ∂L ∩ int K. -/
structure Energies (H : Type*) [AddCommGroup H] [Module ℝ H] where
  K : Module.Dual ℝ H → Set ℝ≥0∞
  L : Module.Dual ℝ H → Set ℝ≥0∞

namespace Energies

variable {H : Type*} [AddCommGroup H] [Module ℝ H] (E : Energies H)

/-- A finite-energy test form in the specified class. -/
def HasTest (φ : Module.Dual ℝ H) : Prop := ∃ x ∈ E.K φ, x < ⊤

/-- The estimate on periods is the Cauchy–Schwarz bound in Lemma C.2.
The second hypothesis is (C.5), with p = m − k. The third supplies the
limits of approximants from Appendix G and the local curvature comparison. -/
structure Estimates (β b : ℝ) (p : ℕ) : Prop where
  period : ∀ (φ : Module.Dual ℝ H) (z : H), ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ x ∈ E.K φ, ENNReal.ofReal ((φ z) ^ 2) ≤ C * x
  monotonicity : ∀ φ, sInf (E.K φ) ≤ ENNReal.ofReal (β ^ p) * sInf (E.L φ)
  approximation : ∀ φ, ∀ x ∈ E.K φ, x < ⊤ → ∃ y ∈ E.L φ, Exhaustion b x y

variable {E} {β b : ℝ} {p : ℕ} {φ : Module.Dual ℝ H}

theorem HasTest.finite (ht : E.HasTest φ) : sInf (E.K φ) < ⊤ := by
  obtain ⟨x, hx, hfin⟩ := ht
  exact (sInf_le hx).trans_lt hfin

/-- A nonzero period forces a positive lower bound on every representative. -/
theorem Estimates.positive (h : E.Estimates β b p) (ht : E.HasTest φ)
    (hφ : φ ≠ 0) : 0 < sInf (E.K φ) := by
  obtain ⟨z, hz⟩ : ∃ z, φ z ≠ 0 := by
    by_contra! hzero
    exact hφ (LinearMap.ext hzero)
  obtain ⟨C, hC, hbound⟩ := h.period φ z
  have hpos := ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero hz)
  have hC₀ : C ≠ 0 := by
    intro hzero
    obtain ⟨x, hx, _⟩ := ht
    have hle := hbound x hx
    rw [hzero, zero_mul] at hle
    exact (not_le_of_gt hpos) hle
  refine lt_of_lt_of_le (ENNReal.div_pos_iff.mpr ⟨hpos.ne', hC.ne⟩) (le_sInf ?_)
  intro x hx
  rw [ENNReal.div_le_iff hC₀ hC.ne, mul_comm]
  exact hbound x hx

/-- Infima need not be attained. The two limits are taken for each
finite-energy competitor separately, before passing to the infimum. -/
theorem Estimates.transfer (h : E.Estimates β b p) (φ : Module.Dual ℝ H) :
    ENNReal.ofReal b * sInf (E.L φ) ≤ sInf (E.K φ) := by
  apply le_sInf
  intro x hx
  rcases lt_or_eq_of_le (le_top : x ≤ ⊤) with hfin | rfl
  · obtain ⟨y, hy, hlim⟩ := h.approximation φ x hx hfin
    exact (mul_le_mul_of_nonneg_left (sInf_le hy) zero_le).trans hlim.bound
  · exact le_top

theorem Estimates.contraction (h : E.Estimates β b p) (hb : 0 < b)
    (φ : Module.Dual ℝ H) :
    sInf (E.K φ) ≤ ENNReal.ofReal (β ^ p / b) * sInf (E.K φ) := by
  have hn := (ENNReal.ofReal_pos.mpr hb).ne'
  apply (ENNReal.mul_le_mul_iff_right hn ENNReal.ofReal_ne_top).mp
  rw [ENNReal.ofReal_div_of_pos hb, ← mul_assoc, ENNReal.mul_div_cancel hn ENNReal.ofReal_ne_top]
  calc
    _ ≤ ENNReal.ofReal b * (ENNReal.ofReal (β ^ p) * sInf (E.L φ)) :=
      mul_le_mul_of_nonneg_left (h.monotonicity φ) zero_le
    _ = ENNReal.ofReal (β ^ p) * (ENNReal.ofReal b * sInf (E.L φ)) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.transfer φ) zero_le

/-- The finite test is essential because infinity is unchanged by
multiplication by a strictly positive scalar. -/
theorem Estimates.class_zero (h : E.Estimates β b p) (hb : 0 < b)
    (hsmall : β ^ p / b < 1) (ht : E.HasTest φ) : φ = 0 := by
  by_contra hφ
  have hle : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (β ^ p / b) := by
    apply (ENNReal.mul_le_mul_iff_left (h.positive ht hφ).ne' ht.finite.ne).mp
    rw [one_mul]
    exact h.contraction hb φ
  exact (not_le_of_gt (ENNReal.ofReal_lt_one.mpr hsmall)) hle

end Energies

/-! ## Uniform convergence of the support functions -/

/-- The limiting and regularized support functions on the unit sphere S.
The origin belongs to the interior of the limiting intersection. -/
structure Supports (S : Type*) [TopologicalSpace S] where
  K : S → ℝ
  C : S → ℝ
  Kreg : ℕ → S → ℝ
  Creg : ℕ → S → ℝ
  continuous_K : Continuous K
  continuous_C : Continuous C
  positive : ∀ u, 0 < C u
  limit_K : TendstoUniformly Kreg K atTop
  limit_C : TendstoUniformly Creg C atTop

namespace Supports

variable {S : Type*} [TopologicalSpace S] (P : Supports S)

def level (γ : ℝ) : Set S := {u | (1 + γ) * P.C u < P.K u}

def regular (i : ℕ) (γ : ℝ) : Set S := {u | (1 + γ) * P.Creg i u < P.Kreg i u}

theorem isOpen_level (γ : ℝ) : IsOpen (P.level γ) :=
  isOpen_lt (continuous_const.mul P.continuous_C) P.continuous_K

theorem antitone : Antitone P.level := by
  intro a b hab u hu
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (add_le_add_right hab 1)
    (P.positive u).le) hu

/-- The two strict gaps provide a uniform margin on both sides of the
regularized level. The closure on the right permits a bounded test form. -/
theorem sandwich [CompactSpace S] [Nonempty S] {a γ d : ℝ} (ha : a < γ) (hd : γ < d) :
    ∀ᶠ i in atTop, P.level d ⊆ P.regular i γ ∧ closure (P.regular i γ) ⊆ P.level a := by
  obtain ⟨u₀, _, hmin⟩ :=
    isCompact_univ.exists_isMinOn univ_nonempty P.continuous_C.continuousOn
  have hgap₀ := lt_min (sub_pos.mpr ha) (sub_pos.mpr hd)
  obtain ⟨ε, he, hε⟩ := exists_between (mul_pos hgap₀ (P.positive u₀))
  have hu : UniformContinuous (fun x : ℝ => (1 + γ) * x) :=
    uniformContinuous_const_smul (1 + γ)
  have hf := P.limit_K.sub (hu.comp_tendstoUniformly P.limit_C)
  refine (Metric.tendstoUniformly_iff.mp hf ε he).mono ?_
  intro i hi
  have herr (u : S) :
      |(P.K u - (1 + γ) * P.C u) - (P.Kreg i u - (1 + γ) * P.Creg i u)| < ε := by
    simpa only [Real.dist_eq, Pi.sub_apply, Function.comp_apply] using hi u
  have hmargin (u : S) : ε < min (γ - a) (d - γ) * P.C u :=
    hε.trans_le (mul_le_mul_of_nonneg_left (hmin (mem_univ u)) hgap₀.le)
  constructor
  · intro u hu
    have hgap := (hmargin u).trans_le
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (P.positive u).le)
    change (1 + d) * P.C u < P.K u at hu
    change (1 + γ) * P.Creg i u < P.Kreg i u
    linarith only [hu, hgap, (abs_sub_lt_iff.mp (herr u)).1]
  · have hclosed : IsClosed {u | (1 + γ) * P.C u - P.K u ≤ ε} :=
      isClosed_le ((continuous_const.mul P.continuous_C).sub P.continuous_K) continuous_const
    have hsub : P.regular i γ ⊆ {u | (1 + γ) * P.C u - P.K u ≤ ε} := by
      intro u hu
      change (1 + γ) * P.Creg i u < P.Kreg i u at hu
      change (1 + γ) * P.C u - P.K u ≤ ε
      linarith only [hu, (abs_sub_lt_iff.mp (herr u)).2]
    intro u hu
    have hlim : (1 + γ) * P.C u - P.K u ≤ ε := closure_minimal hsub hclosed hu
    have hgap := (hmargin u).trans_le
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (P.positive u).le)
    change (1 + a) * P.C u < P.K u
    linarith only [hlim, hgap]

end Supports

/-! ## A threshold independent of the origin and degree -/

noncomputable def cutoff (m : ℕ) (b : ℝ) : ℝ := b ^ (m : ℝ)⁻¹ - 1

theorem cutoff_pos {m : ℕ} {b : ℝ} (hm : 0 < m) (hb : 1 < b) :
    0 < cutoff m b :=
  sub_pos.mpr (Real.one_lt_rpow hb (by positivity))

theorem factor_lt_one {m : ℕ} {b γ : ℝ} (hm : 0 < m) (hb : 1 < b)
    (hγ : 0 < γ) (hsmall : γ < cutoff m b) (k : ℕ) :
    (1 + γ) ^ (m - k) / b < 1 := by
  have hb₀ := zero_lt_one.trans hb
  have hβ : 1 < 1 + γ := by linarith
  have hroot : 1 + γ < b ^ (m : ℝ)⁻¹ := by unfold cutoff at hsmall; linarith
  apply (div_lt_one hb₀).mpr
  calc
    _ ≤ (1 + γ) ^ m := pow_le_pow_right₀ hβ.le (Nat.sub_le _ _)
    _ < (b ^ (m : ℝ)⁻¹) ^ m := pow_lt_pow_left₀ hroot (by positivity) hm.ne'
    _ = b := Real.rpow_inv_natCast_pow hb₀.le hm.ne'

/-! ## From the restriction of classes to the map on homology -/

/-- Only functoriality for inclusions of subsets of S is needed. The
intended group in degree k is real reduced singular homology. -/
structure Homology (S : Type*) where
  group : ℕ → Set S → Type*
  [add : ∀ k U, AddCommGroup (group k U)]
  [mod : ∀ k U, Module ℝ (group k U)]
  induced : ∀ k {U V}, U ⊆ V → group k U →ₗ[ℝ] group k V
  identity : ∀ k U, induced k (Set.Subset.refl U) = LinearMap.id
  comp : ∀ k {U V W} (i : U ⊆ V) (j : V ⊆ W) (x : group k U),
    induced k j (induced k i x) = induced k (i.trans j) x

attribute [instance] Homology.add Homology.mod

namespace Homology

variable {S : Type*} (A : Homology S)

/-- The algebraic dual separates points over ℝ, even for infinite rank. -/
theorem zero_of_dual {k : ℕ} {U V : Set S} (i : U ⊆ V)
    (h : ∀ φ : Module.Dual ℝ (A.group k V), φ.comp (A.induced k i) = 0) :
    A.induced k i = 0 := by
  apply LinearMap.ext
  intro x
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro φ
  exact LinearMap.congr_fun (h φ) x

variable [TopologicalSpace S]

/-- Classes defined on a neighborhood of the closed level have a
finite-energy test on the open level, as supplied by the Gauss pullback. -/
def TestsNear (k : ℕ) (U : Set S) (E : Energies (A.group k U)) : Prop :=
  ∀ V : Set S, IsOpen V → ∀ j : closure U ⊆ V, ∀ φ : Module.Dual ℝ (A.group k V),
    E.HasTest (φ.comp (A.induced k (subset_closure.trans j)))

/-- Vanishing after factoring the inclusion through a regularized level W. -/
theorem through_regular {k p : ℕ} {β b : ℝ} {U W V : Set S}
    {E : Energies (A.group k W)} (hE : E.Estimates β b p) (ht : A.TestsNear k W E)
    (hb : 0 < b) (hsmall : β ^ p / b < 1) (i : U ⊆ W) (j : closure W ⊆ V)
    (hV : IsOpen V) : A.induced k (i.trans (subset_closure.trans j)) = 0 := by
  have hmid : A.induced k (subset_closure.trans j) = 0 :=
    A.zero_of_dual _ fun φ => hE.class_zero hb hsmall (ht V hV j φ)
  apply LinearMap.ext
  intro x
  rw [← A.comp k i (subset_closure.trans j), hmid]
  rfl

/-- Inputs on the sequence of regularized pairs. The test and comparison
hypotheses concern individual regularized levels. Neither postulates a
vanishing map, and neither compares homology at two limiting levels. -/
structure Regularization (P : Supports S) (n : ℕ) (b : ℝ) where
  energy : ∀ k γ i, Energies (A.group k (P.regular i γ))
  estimates : ∀ k, 1 ≤ k → k ≤ n - 3 → ∀ γ, 0 < γ → γ < cutoff (n - 1) b →
    ∀ᶠ i in atTop, (energy k γ i).Estimates (1 + γ) b (n - 1 - k)
  tests : ∀ k, 1 ≤ k → k ≤ n - 3 → ∀ γ, 0 < γ → γ < cutoff (n - 1) b →
    ∀ᶠ i in atTop, A.TestsNear k (P.regular i γ) (energy k γ i)

variable [CompactSpace S] [Nonempty S]

/-- The map in Lemma 6.2 at prescribed levels. A single intermediate
level suffices. The approximation index may depend on the level gaps. -/
theorem inclusion_zero {P : Supports S} {n k : ℕ} {b γ₁ γ₂ : ℝ}
    (hn : 4 ≤ n) (hb : 1 < b) (R : A.Regularization P n b)
    (hk : 1 ≤ k) (hk' : k ≤ n - 3) (h₁ : 0 < γ₁) (h : γ₁ < γ₂)
    (h₂ : γ₂ < cutoff (n - 1) b) : A.induced k (P.antitone h.le) = 0 := by
  obtain ⟨γ, ha, hd⟩ := exists_between h
  have hγ := h₁.trans ha
  have hsmall := hd.trans h₂
  have hfactor := factor_lt_one (by omega : 0 < n - 1) hb hγ hsmall k
  obtain ⟨i, ⟨hi, hj⟩, hE, ht⟩ := ((P.sandwich ha hd).and
    ((R.estimates k hk hk' γ hγ hsmall).and (R.tests k hk hk' γ hγ hsmall))).exists
  exact A.through_regular hE ht (zero_lt_one.trans hb) hfactor hi hj (P.isOpen_level γ₁)

/-- A common threshold for every origin and every intervening degree.
The lower bound on the support of C may vary with the origin. -/
theorem vanishing {O : Type*} (P : O → Supports S) {n : ℕ} {b : ℝ}
    (hn : 4 ≤ n) (hb : 1 < b) (R : ∀ o, A.Regularization (P o) n b) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ o, ∀ k, 1 ≤ k → k ≤ n - 3 →
      ∀ γ₁ γ₂ : ℝ, 0 < γ₁ → ∀ h : γ₁ < γ₂, γ₂ < γ₀ →
        A.induced k ((P o).antitone h.le) = 0 := by
  refine ⟨cutoff (n - 1) b, cutoff_pos (by omega) hb, ?_⟩
  intro o k hk hk' γ₁ γ₂ h₁ h h₂
  exact A.inclusion_zero hn hb (R o) hk hk' h₁ h h₂

end Homology

end Dar.Vanishing
