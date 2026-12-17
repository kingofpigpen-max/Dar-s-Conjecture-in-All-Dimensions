module

public import Dar.Alternative
public import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchel
public import PaperLib.Geometry.Convex.MixedVolume.MinkowskiPolytope

@[expose] public section

/-!
# Mixed volume comparison for a pure cut

The two measures of a piece add to its surface area measure. Testing
them on the corresponding pieces of the two original bodies gives an
upper bound for the volume radius of any translated intersection.
Equality identifies both its shape and the supporting planes on the
two measures.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Cut

open Competitor Dar.Dual

variable {n : ℕ} {A X Y Z : ConvexBody (E n)} {μ ν : Measure (U n)} {z : E n}

/-- Minkowski's first inequality and its equality case in the normalization
of the pairing. The origin need not be interior to either body. -/
theorem first_comparison (hn : 2 ≤ n) (ha : (interior (A : Set (E n))).Nonempty)
    (hi : (interior (Z : Set (E n))).Nonempty) :
    size Z * size A ^ (n-1) ≤ pair (areaMeasure (n-1) A) Z ∧
      (size Z * size A ^ (n-1) = pair (areaMeasure (n-1) A) Z →
        ∃ (r : ℝ) (a : E n), 0 < r ∧ Z = a +ᵥ (r • A)) := by
  have hn' : 1 ≤ n := by omega
  have hpair : mixedQuermassintegral (n-n) A Z = pair (areaMeasure (n-1) A) Z :=
    mixedQuermassintegral_eq_inv_mul_integral_areaMeasure hn' le_rfl A Z
  have hpow : (size Z * size A ^ (n-1)) ^ n =
      quermassintegralMixed (n-n) A ^ (n-1) * quermassintegralMixed (n-n) Z := by
    have he (B : ConvexBody (E n)) : size B ^ n = volume.real (B : Set (E n)) :=
      Real.rpow_inv_natCast_pow measureReal_nonneg (by omega)
    rw [Nat.sub_self, quermassintegralMixed_zero hn', quermassintegralMixed_zero hn',
      mul_comm, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, he, he]
  rw [← hpair]
  constructor
  · apply le_of_pow_le_pow_left₀ (show n ≠ 0 by omega) (mixedQuermassintegral_nonneg _ _ _)
    rw [hpow]
    exact quermassintegralMixed_genMinkowski hn le_rfl A Z
  · intro he
    apply isHomotheticSet_coe_iff.mp
    apply PaperLib.Convex.IsHomotheticSet.symm
    apply (quermassintegralMixed_genMinkowski_eq_iff hn le_rfl ha hi).mp
    rw [← he,hpow]

private theorem probe (σ : Measure (U n)) [IsFiniteMeasure σ] (X : ConvexBody (E n)) :
    Integrable (h X) σ :=
  (Convex.continuous_innerSupportFun_sphere X).integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact

/-- Balance removes the translating vector from the support pairing. -/
theorem pair_vadd [IsFiniteMeasure ν] (hb : (∫ u : U n, (u : E n) ∂ν) = 0)
    (z : E n) (Y : ConvexBody (E n)) : pair ν (z +ᵥ Y) = pair ν Y := by
  have hi : Integrable (fun u : U n => (u : E n)) ν :=
    continuous_subtype_val.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have he : h (z +ᵥ Y) = fun u => ⟪z,u.val⟫ + h Y u :=
    funext fun u => innerSupportFun_vadd _ _ _
  unfold pair
  rw [he,integral_add (hi.const_inner z) (probe _ _),integral_inner hi,hb,
    inner_zero_right,zero_add]

/-- Monotonicity with contact at equality. -/
theorem pair_of_subset (hn : 0 < n) (μ : Measure (U n)) [IsFiniteMeasure μ]
    (hs : (Z : Set (E n)) ⊆ X) :
    pair μ Z ≤ pair μ X ∧ (pair μ Z = pair μ X → ∀ᵐ u ∂μ, h Z u = h X u) := by
  have hle : h Z ≤ h X := fun _ => innerSupportFun_le_iff.mpr fun _ hx =>
    X.inner_le_innerSupportFun _ (hs hx)
  constructor
  · exact mul_le_mul_of_nonneg_left (integral_mono (probe μ Z) (probe μ X) hle) (by positivity)
  intro he
  have he' : (∫ u, h Z u ∂μ) = ∫ u, h X u ∂μ :=
    mul_left_cancel₀ (show (n : ℝ)⁻¹ ≠ 0 by positivity) he
  have hz : (∫ u, (h X - h Z) u ∂μ) = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub (probe _ _) (probe _ _), he', sub_self]
  have hzero := (integral_eq_zero_iff_of_nonneg (sub_nonneg.mpr hle)
    ((probe μ X).sub (probe μ Z))).mp hz
  exact hzero.mono fun _ hu => (sub_eq_zero.mp hu).symm

/-- The pure cut comparison. Taking `z` to maximize overlap gives the
desired estimate for M. Equality forces homothety of the maximizing
intersection with the reference piece and contact in both measures. -/
theorem pure_comparison (hn : 2 ≤ n) (ha : (interior (A : Set (E n))).Nonempty)
    (hs : areaMeasure (n-1) A = μ + ν)
    (hb : (∫ u : U n, (u : E n) ∂ν) = 0)
    (hz : (Z : Set (E n)) = (X : Set (E n)) ∩ (z +ᵥ (Y : Set (E n))))
    (hi : (interior (Z : Set (E n))).Nonempty) :
    size Z * size A ^ (n-1) ≤ pair μ X + pair ν Y ∧
      (size Z * size A ^ (n-1) = pair μ X + pair ν Y →
        (∃ (r : ℝ) (a : E n), 0 < r ∧ Z = a +ᵥ (r • A)) ∧
        (∀ᵐ u ∂μ, h Z u = h X u) ∧ (∀ᵐ u ∂ν, h Z u = h (z +ᵥ Y) u)) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le (areaMeasure (n-1) A)
    ((Measure.le_add_right le_rfl).trans_eq hs.symm)
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le (areaMeasure (n-1) A)
    ((Measure.le_add_left le_rfl).trans_eq hs.symm)
  have hn' : 0 < n := by omega
  obtain ⟨h₁,e₁⟩ := first_comparison hn ha hi
  obtain ⟨h₂,e₂⟩ := pair_of_subset hn' μ (hz.subset.trans inter_subset_left)
  obtain ⟨h₃,e₃⟩ := pair_of_subset hn' ν
    (show (Z : Set (E n)) ⊆ (↑(z +ᵥ Y) : Set (E n)) from hz.subset.trans inter_subset_right)
  rw [hs, pair_add] at h₁ e₁
  rw [← pair_vadd hb z Y]
  refine ⟨h₁.trans (add_le_add h₂ h₃),fun he => ?_⟩
  exact ⟨e₁ (by linarith only [h₁,h₂,h₃,he]), e₂ (by linarith only [h₁,h₂,h₃,he]),
    e₃ (by linarith only [h₁,h₂,h₃,he])⟩

/-- In the equal-volume case the homothety is a translation. -/
theorem pure_comparison_eq (hn : 2 ≤ n) (ha : (interior (A : Set (E n))).Nonempty)
    (hs : areaMeasure (n-1) A = μ + ν)
    (hb : (∫ u : U n, (u : E n) ∂ν) = 0)
    (hz : (Z : Set (E n)) = (X : Set (E n)) ∩ (z +ᵥ (Y : Set (E n))))
    (hi : (interior (Z : Set (E n))).Nonempty)
    (hv : volume.real (Z : Set (E n)) = volume.real (A : Set (E n)))
    (he : size Z * size A ^ (n-1) = pair μ X + pair ν Y) :
    (∃ a : E n, Z = a +ᵥ A) ∧ (∀ᵐ u ∂μ, h Z u = h X u) ∧
      (∀ᵐ u ∂ν, h Z u = h (z +ᵥ Y) u) := by
  obtain ⟨hh, hμ, hν⟩ := (pure_comparison hn ha hs hb hz hi).2 he
  have hn' : 1 ≤ n := by omega
  refine ⟨isTranslateSet_coe_iff.mp ?_,hμ,hν⟩
  apply isTranslateSet_of_isHomotheticSet_of_quermassintegralMixed_eq hn' le_rfl ha
    (isHomotheticSet_coe_iff.mpr hh)
  rw [Nat.sub_self, quermassintegralMixed_zero hn', quermassintegralMixed_zero hn', hv]

end Dar.Cut
