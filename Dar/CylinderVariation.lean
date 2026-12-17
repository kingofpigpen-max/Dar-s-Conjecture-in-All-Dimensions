module

public import Dar.Cylinder
public import Dar.PureComparison

@[expose] public section

/-!
# First variation with a cylindrical constraint

A contact normal orthogonal to the kernel tests the projected summand
just as it tests the original summand. The two parts of the area measure
therefore control the volume after enlarging the projected summand,
without an area formula for the boundary of the cylinder.
-/

open MeasureTheory Set ConvexBody Filter
open scoped Pointwise RealInnerProductSpace

namespace Dar.Competitor
open Dar.Dual

variable {n r : ℕ} {K L C Z : ConvexBody (E n)} {μ ν : Measure (U n)} {t : ℝ}

/-- Compare a test body with the supporting planes on the first
contact measure. It may extend beyond the other supporting planes. -/
theorem pair_le_of_envelope [IsFiniteMeasure μ] (hs : (Z : Set (E n)) ⊆ Prism.envelope K μ) :
    pair μ Z ≤ pair μ K := by
  have hi (A : ConvexBody (E n)) : Integrable (h A) μ :=
    (Convex.continuous_innerSupportFun_sphere A).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  refine mul_le_mul_of_nonneg_left (integral_mono_ae (hi _) (hi _) ?_) (by positivity)
  filter_upwards [Measure.support_mem_ae (μ := μ)] with u hu
  exact innerSupportFun_le_iff.mpr fun x hx => hs hx u hu

/-- The projected constraint on the first summand and the ordinary
constraint on the second give the same support bound as a Minkowski
perturbation of the original pair. -/
theorem Contacts.cylinder_comparison (hc : Contacts K L C μ ν) (hn : 2 ≤ n)
    (T : E n →L[ℝ] E r) (hs : ∀ u ∈ μ.support, u.val ∈ (LinearMap.ker T.toLinearMap)ᗮ)
    (H : ConvexBody (E n)) (ht : 0 ≤ t) (z : E n)
    (hi : (interior (Z : Set (E n))).Nonempty)
    (hz : (Z : Set (E n)) ⊆ (z +ᵥ (L : Set (E n))) ∩
      T ⁻¹' (T '' (↑(K + t • H) : Set (E n)))) :
    size Z ≤ 1 + t * pair μ H := by
  have hn' : 0 < n := by omega
  have := hc.finite
  have := hc.symm.finite
  have hfirst := (Cut.first_comparison hn (A := C) ⟨0,hc.inside⟩ hi).1
  have harea : areaMeasure (n-1) C = μ + ν :=
    (Convex.lpSurfaceAreaMeasure_one_eq_areaMeasure hn' C hc.inside).symm.trans hc.split
  have hsize : size C = 1 := by rw [size, hc.unit, Real.one_rpow]
  rw [hsize, one_pow, mul_one, harea, pair_add] at hfirst
  have hleft : pair μ Z ≤ pair μ (K + t • H) :=
    pair_le_of_envelope ((hz.trans inter_subset_right).trans
      (cylinder_subset_envelope (K + t • H) T hs))
  have hright : pair ν Z ≤ pair ν L := by
    rw [← Cut.pair_vadd hc.balance z L]
    apply (Cut.pair_of_subset hn' ν _).1
    rw [coe_vadd]
    exact hz.trans inter_subset_left
  have htotal : pair μ K + pair ν L = 1 := by
    have he := pair_self hn' hc.inside
    rw [hc.unit, hc.split, pair_add] at he
    unfold pair at he
    rw [integral_congr_ae hc.left, integral_congr_ae hc.right] at he
    exact he
  have hscale : pair μ (t • H) = t * pair μ H := by
    have hfun : h (t • H) = fun u => t * h H u :=
      funext fun u => innerSupportFun_smul ht _ u.val
    rw [pair, hfun, integral_const_mul, mul_left_comm]
    rfl
  refine hfirst.trans ((add_le_add hleft hright).trans_eq ?_)
  rw [pair_sum, hscale, add_right_comm, htotal]

/-- Uniform upper bound for every translation of the second body. -/
theorem Contacts.cylinder_variation (hc : Contacts K L C μ ν) (hn : 2 ≤ n)
    (T : E n →L[ℝ] E r) (hs : ∀ u ∈ μ.support, u.val ∈ (LinearMap.ker T.toLinearMap)ᗮ)
    (H : ConvexBody (E n)) (hH : (0 : E n) ∈ H) (ht : 0 ≤ t) (z : E n) :
    volume.real ((z +ᵥ (L : Set (E n))) ∩ T ⁻¹' (T '' (↑(K + t • H) : Set (E n)))) ≤
      (1 + t * pair μ H) ^ n := by
  let S := (z +ᵥ (L : Set (E n))) ∩ T ⁻¹' (T '' (↑(K + t • H) : Set (E n)))
  have hconv : Convex ℝ S := (L.convex.vadd z).inter
    (((K + t • H).convex.linear_image T.toLinearMap).linear_preimage T.toLinearMap)
  have hcomp : IsCompact S := (L.isCompact.vadd z).inter_right
    (((K + t • H).isCompact.image T.continuous).isClosed.preimage T.continuous)
  change volume.real S ≤ _
  rcases (interior S).eq_empty_or_nonempty with hem | hi
  · have hz : volume S = 0 := hconv.addHaar_eq_zero_iff_interior_eq_empty.mpr hem
    have hpos : 0 ≤ pair μ H := by
      refine mul_nonneg (by positivity) (integral_nonneg fun u => ?_)
      simpa only [h, inner_zero_left, Pi.zero_apply] using inner_le_innerSupportFun u.val hH
    rw [Measure.real, hz, ENNReal.toReal_zero]
    positivity
  let Z : ConvexBody (E n) := ⟨S, hconv, hcomp, hi.mono interior_subset⟩
  have hbound := hc.cylinder_comparison hn T hs H ht z (Z := Z) hi Subset.rfl
  have he : size Z ^ n = volume.real S :=
    Real.rpow_inv_natCast_pow measureReal_nonneg (show n ≠ 0 by omega)
  rw [← he]
  exact pow_le_pow_left₀ (Real.rpow_nonneg measureReal_nonneg _) hbound _

end Dar.Competitor
