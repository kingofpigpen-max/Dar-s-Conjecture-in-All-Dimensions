module

public import Dar.PerturbedTests
public import Dar.PerturbedCompare

@[expose] public section

/-!
# Variation at a minimum of the perturbed problem

The moving body is the Wulff body with the varied support data.
Majorizing the overlap, the first mixed volumes in the penalty, and
the first mixed volume of the enlarged sum gives an upper test
touching the denominator at zero.
-/

open MeasureTheory Set Filter Topology ConvexBody Convex
open scoped Pointwise RealInnerProductSpace

namespace Dar.Perturbed
open Competitor

variable {n : ℕ} {K L K₀ L₀ C : ConvexBody (E n)} {μ ν : Measure (U n)}
    {t ε w : ℝ} {f : U n → ℝ}

private theorem overlap (hn : 0 < n) (hc : Contacts K L C μ ν)
    (hf : Continuous f) (hx : IsOriginConvexBody (perturb K f t))
    (hm : 0 < 1 + t*((∫ u, f u ∂μ) / n)) (z : E n) :
    volume.real (perturb K f t ∩ (z +ᵥ (L : Set (E n)))) ≤
      (1+t*((∫ u, f u ∂μ) / n))^n := by
  by_cases he : (perturb K f t ∩ (z +ᵥ (L : Set (E n)))).Nonempty
  · let Y : ConvexBody (E n) := ⟨_,hx.convex.inter (L.convex.vadd z),
      hx.isCompact.inter_right (L.isCompact.vadd z).isClosed,he⟩
    have := hc.finite
    have := hc.symm.finite
    exact overlap_majorant hn hc hf (Z := Y) rfl
  rw [not_nonempty_iff_eq_empty.mp he,measureReal_empty]
  exact (pow_pos hm n).le

noncomputable def massTest (μ : Measure (U n)) (f : U n → ℝ) :=
  (∫ u, f u ∂μ) / n

private theorem Minimizer.bound_test (hmin : Minimizer w ε K₀ L₀ K L) (hn : 2 ≤ n)
    (hw : 1/2 < w) (hw' : w < 1) (hε : 0 ≤ ε) (hc : Contacts K L C μ ν)
    (hk : (0 : E n) ∈ interior (K : Set (E n))) (hf : Continuous f) :
    ∀ᶠ t in 𝓝 (0:ℝ),
      denominator w ε ((volume.real (perturb K f t)) ^ (n:ℝ)⁻¹ * v L)
        (1+t*massTest μ f) (linear K₀ L₀ K L+t*penaltyTest K₀ L₀ f) ≤
      T w ε K₀ L₀ K L 1 / volume.real (Z ε (K+L) : Set (E n)) *
        (volume.real (Z ε (K+L) : Set (E n)) + t*sumTest ε (K+L) f) := by
  have hn' : 0 < n := by omega
  have hm : ∀ᶠ t in 𝓝 (0:ℝ), 0 < 1+t*massTest μ f :=
    (show Continuous (fun t : ℝ => 1+t*massTest μ f) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by simp))
  filter_upwards [hm,eventually_isOriginConvexBody_wulffPerturb
    ((isOriginConvexBody_toConvexBody_iff K).mpr hk) hf] with t ht hx
  have h₁ : IsOriginConvexBody (perturb K f t) := by
    simpa only [wulffPerturb_def, supportFun_eq_innerSupportFun, perturb, h] using hx
  let X : ConvexBody (E n) := ⟨_,h₁.convex,h₁.isCompact,⟨0,interior_subset h₁.zero_mem_interior⟩⟩
  have hi : (interior (X : Set (E n))).Nonempty := ⟨0,h₁.zero_mem_interior⟩
  have hX (u) : h X u ≤ h K u + t*f u :=
    innerSupportFun_le_iff.mpr fun _ hv => mem_wulffShape_iff.mp hv u
  have hpen := penalty_test hn' K₀ L₀ L hf hX
  have hsum := sum_test hn' ε L hf hX
  refine le_trans ?_ ((hmin.compare_first hn hw hw' hi hmin.toNormalized.right ht
    (overlap hn' hc hf h₁ ht)).trans (mul_le_mul_of_nonneg_left hsum
      (div_nonneg hmin.positive.le measureReal_nonneg)))
  rw [T_eq,denominator,denominator]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (sub_le_sub hpen le_rfl) hε) _

/-- The first identity of (B.2), before division by the denominator.
The origin need only lie inside the body being varied. -/
theorem Minimizer.variation (hmin : Minimizer w ε K₀ L₀ K L) (hn : 2 ≤ n)
    (hw : 1/2 < w) (hw' : w < 1) (hε : 0 ≤ ε) (hc : Contacts K L C μ ν)
    (hk : (0 : E n) ∈ interior (K : Set (E n))) (hf : Continuous f) :
    (w*(v K*v L)^w + ε*Real.sqrt (v K*v L)) *
        (test K f / volume.real (K : Set (E n))) =
      T w ε K₀ L₀ K L 1 / volume.real (Z ε (K+L) : Set (E n)) * sumTest ε (K+L) f +
      (2*w-1)*(v K*v L)^w * massTest μ f + ε*penaltyTest K₀ L₀ f := by
  have hn' : 0 < n := by omega
  let U' (t : ℝ) := volume.real (perturb K f t)
  have h₀ : U' 0 = volume.real (K : Set (E n)) := by
    simp [U',perturb,h,wulffShape_innerSupportFun_eq]
  have hv : 0 < v K := v_pos hmin.toNormalized.left
  have hp : 0 < U' 0 := h₀.symm ▸ (v_pow hn' K ▸ pow_pos hv n)
  have hd : HasDerivAt U' (∫ u, f u ∂areaMeasure (n-1) K) 0 := by
    have he : area K = areaMeasure (n-1) K :=
      lpSurfaceAreaMeasure_one_eq_areaMeasure hn' K hk
    rw [← he]
    exact hasDerivAt_volumeReal_wulffShape K hk hf
  have hd' := product_derivative hn' hp hd (v L)
  rw [h₀,div_eq_inv_mul (∫ u, f u ∂areaMeasure (n-1) K) (n:ℝ)] at hd'
  have ht := hmin.bound_test hn hw hw' hε hc hk hf
  refine denominator_stationary (mul_pos hv (v_pos hmin.toNormalized.right)) ?_ hd' ?_ ht
  · rw [h₀]; rfl
  · rw [div_mul_cancel₀ _ ((v_pow hn' _).symm.trans_ne
      (pow_ne_zero _ (hmin.toNormalized.v_Z_pos hn' ε).ne'))]
    rfl

end Dar.Perturbed
