module

public import Dar.IntersectionParameters
public import Dar.MinimumComparison

@[expose] public section

/-!
# The exponent in the local estimate

Translate the intersection to the chosen origin and shrink the first
body by the reciprocal of the higher level. The power of the support
gap cancels on the two sides. The surface measure and the exterior
power of the shape operator leave the factor a to the power n−1−k.
-/

open MeasureTheory Set ConvexBody Filter Topology Metric
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary.Intersection
open Competitor

variable {n : ℕ} {K L C Y : ConvexBody (E n)} {t r β : ℝ} {x y z o : E n} {u v : U n}

open Module Vanishing TauCeti
open scoped Manifold

variable {k m : ℕ} {a s δ ε : ℝ} {S : Set (U n)}

theorem combine {U V W X B : ℝ≥0∞} (ha : 0 < a) (hd : 0 < δ)
    (h₁ : U ≤ ENNReal.ofReal (((1+δ)*a)^(k+1)) * V)
    (h₂ : ENNReal.ofReal ((a⁻¹)^m) * V ≤ ENNReal.ofReal (1+δ) * W)
    (h₃ : W ≤ ENNReal.ofReal ((a⁻¹)^(k+1)) * X)
    (h₄ : X ≤ B) : U ≤ ENNReal.ofReal ((1+δ)^(k+1)*a^m*(1+δ)) * B := by
  have he : V = ENNReal.ofReal (a^m) * (ENNReal.ofReal ((a⁻¹)^m) * V) := by
    rw [← mul_assoc,← ENNReal.ofReal_mul (by positivity),← mul_pow,mul_inv_cancel₀ ha.ne',
      one_pow,ENNReal.ofReal_one,one_mul]
  rw [he] at h₁
  refine (h₁.trans (mul_le_mul_right (mul_le_mul_right h₂ _) _)).trans ?_
  refine le_trans (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right
    (h₃.trans (mul_le_mul_right h₄ _)) _) _) _) ?_
  simp only [← mul_assoc]
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),mul_pow,inv_pow]
  apply le_of_eq
  congr 2
  field_simp

variable [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]

theorem compare_parallel (hn : 2 ≤ n) (hs : 0 < s) (he : K = Y+s • unitBall n)
    (hi : (interior (K : Set (E n))).Nonempty)
    (ho : o ∈ interior (C : Set (E n))) (hβ : 1 ≤ β) (ha : β < a)
    (hr : 0 < r) (hδ : 0 < δ)
    (hL : Smoothing.LocalComparison (-o +ᵥ (C+r • unitBall n))
      (a⁻¹ • (-o +ᵥ K)) (-o +ᵥ C) (a⁻¹ • (-o +ᵥ Y)))
    (hk : 1 ≤ k) (hk' : k ≤ n-3)
    (φ : Module.Dual ℝ (singularGroup k (domain K C o β)))
    (hS : IsCompact S) (ht : S ⊆ domain K C o β)
    (hgap : ∀ u ∈ S, 0 < shiftedGap K C o a r u ∧
      gap K C o β u ≤ ((1+δ)*a) * shiftedGap K C o a r u) :
    ∃ T : Set (U n), IsCompact T ∧ T ⊆ domain K C o a ∧
      Smoothing.minimum K Y (gap K C o β) S hk φ ≤
        ENNReal.ofReal ((1+δ)^(k+1)*a^(n-1-k)*(1+δ)) *
          Smoothing.minimum (C+r • unitBall n) C (gap K C o β) T hk φ := by
  have hpa : 0 < a := by linarith
  have hdom : ∀ u, 0 < shiftedGap K C o a r u → u ∈ domain K C o β :=
    fun _ h => domain_le ho ha (shiftedGap_domain hpa hr h)
  obtain ⟨T,hT,hp,hc⟩ := hL.infimum hdom hk hk' φ hS (fun _ hu => (hgap _ hu).1) hδ
  have htd : T ⊆ domain K C o a := fun u hu => shiftedGap_domain hpa hr (hp u hu)
  have hi' : (interior (↑(-o +ᵥ K) : Set (E n))).Nonempty := by
    rw [coe_vadd,interior_vadd]; exact hi.image _
  have hcr := (show (interior (C : Set (E n))).Nonempty from ⟨o,ho⟩).mono
    (interior_mono (parallel_subset C r))
  rw [Smoothing.minimum_dilate hn hi' hS.measurableSet (inv_pos.mpr hpa) _ _ hk (by omega),
    Smoothing.minimum_shift hn hi hS.measurableSet,
    Smoothing.minimum_shift hn hcr hT.measurableSet] at hc
  have h₁ := Smoothing.minimum_weight hn hs he hi hS ht (continuous_gap K C o β)
    (shiftedGap_continuous K C o a r) (b:=(1+δ)*a) (by positivity)
    (fun u hu => (show 0 < gap K C o β u from ht hu).le) (fun u hu => (hgap u hu).2) hk φ
  have h₂ := Smoothing.minimum_weight hn hr rfl hcr hT (htd.trans (domain_le ho ha))
    (shiftedGap_continuous K C o a r) (continuous_gap K C o β) (inv_pos.mpr hpa)
    (fun u hu => (hp u hu).le) (fun u _ => shiftedGap_upper ho hpa ha hr u) hk φ
  exact ⟨T,hT,htd,combine hpa hδ h₁ hc h₂ le_rfl⟩

end Dar.Boundary.Intersection
