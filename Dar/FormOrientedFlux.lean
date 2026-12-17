module

public import Dar.FormHessianEnergy

@[expose] public section

/-!
# Oriented evaluation of the chart flux

On an oriented tangent frame the flux form has the sign of the
outward normal component of the flux. Both the tangent frame and
the linear coordinate map can have arbitrary scale.
-/

open Module ContinuousLinearMap
open scoped RealInnerProductSpace

namespace Dar.Forms

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n k : ℕ} (b : OrthonormalBasis (Fin (n+1)) ℝ V)
  {L : V →L[ℝ] ℝ} {z : Fin n → V} {A : V →L[ℝ] V} {j : Fin (n+1)}

theorem tangent_volume {v w : V} (hn : L w ≠ 0)
    (hz : ∀ i, L (z i) = 0) (hv : L v = 0) :
    (chartVolume b).curryLeft v z = 0 := by
  rw [ContinuousAlternatingMap.curryLeft_apply_apply,chartVolume_apply]
  by_contra h
  have hs := (b.toBasis.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr h)).2
  have he : Submodule.span ℝ (Set.range (Matrix.vecCons v z)) ≤ LinearMap.ker L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change L (Matrix.vecCons v z i) = 0
    cases i using Fin.cases
    · exact hv
    · exact hz _
  rw [hs] at he
  exact hn (he (Submodule.mem_top (R := ℝ) (x := w)))

theorem normal_volume (ha : A.IsInvertible)
    (hn : L (A (b j)) ≠ 0) (ht : ∀ i, i ≠ j → L (A (b i)) = 0)
    (hz : ∀ i, L (z i) = 0) (v : V) :
    (chartVolume b).curryLeft v z =
      ⟪b j,A.inverse v⟫ * (chartVolume b).curryLeft (A (b j)) z := by
  have hv : v = A (∑ i, ⟪b i,A.inverse v⟫ • b i) := by
    rw [b.sum_repr',ha.self_apply_inverse]
  conv_lhs => rw [hv]
  simp only [map_sum,map_smul,ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · intro i _ hij
    rw [tangent_volume b hn hz (ht i hij),mul_zero]
  simp

namespace Projective

variable {F H : V → ℝ} {x : V} {α : V → Form V (k+1)}

theorem normal_flux (hg : ∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫)
    (α : V → Form V (k+1)) (j : Fin (n+1)) :
    flux b ((α x).compContinuousLinearMap A) (chartFirst b A F α x) j =
      (components b A).det ^ 2 * ⟪b j,A.inverse
        (fluxVector b (tensor F H x) (α x) (covariantLinear F α x))⟫ := by
  have h := weightedFlux_change b (tensor F H x) (α x)
    (covariantLinear F α x) (normalized_invertible hg) j
  rw [normalized_iff.mp hg,weightedFlux_id] at h
  exact h

/-- The first vector precedes the tangent frame in the boundary orientation. -/
theorem chartFlux_nonpos (hx : 0 < F x)
    (hg : ∀ v w, metric F H x (A v) (A w) = ⟪v,w⟫)
    (hn : L (A (b j)) ≠ 0) (ht : ∀ i, i ≠ j → L (A (b i)) = 0)
    (hz : ∀ i, L (z i) = 0) (ho : 0 ≤ (chartVolume b).curryLeft (A (b j)) z)
    (h : flux b ((α x).compContinuousLinearMap A) (chartFirst b A F α x) j ≤ 0) :
    chartFlux b F H α x z ≤ 0 := by
  rw [normal_flux b hg] at h
  have hp : 0 < (components b A).det ^ 2 := by
    apply lt_of_le_of_ne (sq_nonneg _)
    intro he
    have e := normalized_det b hg
    rw [← he,zero_mul] at e
    exact zero_ne_one e
  rw [chartFlux,fluxForm,ContinuousAlternatingMap.smul_apply,smul_eq_mul,
    normal_volume b (normalized_invertible hg) hn ht hz]
  have hd : 0 ≤ (density (n+1) F x)⁻¹ := by rw [density,inv_inv]; positivity
  exact mul_nonpos_of_nonneg_of_nonpos hd
    (mul_nonpos_of_nonpos_of_nonneg (nonpos_of_mul_nonpos_right h hp) ho)

end Projective

end

end Dar.Forms
