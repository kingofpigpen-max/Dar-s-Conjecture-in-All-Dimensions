module

public import Dar.Stationarity

@[expose] public section

/-!
# Nonvanishing of the contact measures

If one contact measure vanishes, the support function of the other body
agrees almost everywhere with that of the intersection for its surface
area measure. Minkowski's first inequality then bounds the volume of that
body by one. For a minimizing pair below one this contradicts the ordinary
Brunn–Minkowski inequality.
-/

open MeasureTheory Set Convex
open scoped Pointwise

namespace Dar.Competitor

variable {n : ℕ} {P : Bodies n} {K L C : ConvexBody (E n)}
variable {μ ν : Measure (U n)} {w : ℝ}

/-- If the first measure vanishes, the second body has volume at most one. -/
theorem Contacts.volume_le_of_zero (hc : Contacts K L C μ ν) (hn : 0 < n) (hμ : μ = 0) :
    volume.real (L : Set (E n)) ≤ 1 := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hs : area C = ν := by rw [hc.split, hμ, zero_add]
  have hi : (∫ u, h C u ∂area C) = (∫ u, h L u ∂area C) := by
    rw [hs]
    exact integral_congr_ae hc.right
  have hself := inv_finrank_mul_integral_rpow_lpSurfaceAreaMeasure_self 1 C hc.inside
  simp only [Real.rpow_one, finrank_euclideanSpace_fin, hc.unit] at hself
  change (n : ℝ)⁻¹ * (∫ u, h C u ∂area C) = 1 at hself
  have hfirst := classical_minkowski_first_inequality_lpSurfaceAreaMeasure_one C L hc.inside
  rw [hc.unit, one_pow, one_mul, finrank_euclideanSpace_fin] at hfirst
  change volume.real (L : Set (E n)) ≤ ((n : ℝ)⁻¹ * (∫ u, h L u ∂area C)) ^ n at hfirst
  rwa [← hi, hself, one_pow] at hfirst

/-- Both volumes strictly exceed the normalized maximum overlap. At either
endpoint the Dar bound reduces to the Brunn–Minkowski inequality. -/
theorem Position.strict_volumes (h : Position P K L C) (hn : 0 < n)
    (G : Geometry) (hw : 1/2 < w) (hw' : w < 1) (hp : (G.data w).Minimizer w n P)
    (hdrop : (G.data w).D n < 1) :
    1 < volume.real P.K ∧ 1 < volume.real P.L := by
  have hdim : Module.finrank ℝ (E n) ≠ 0 := by
    rw [finrank_euclideanSpace_fin]
    exact hn.ne'
  have hbm := TauCeti.volume_real_rpow_add_volume_real_rpow_le hdim K.nonempty L.nonempty
    L.isCompact.measurableSet.nullMeasurableSet (K.isCompact.add L.isCompact).measure_lt_top.ne
  rw [finrank_euclideanSpace_fin, h.left, h.right, ← ConvexBody.coe_add, h.sum] at hbm
  have hunit : P.M = 1 := hp.normalized
  have hfail : ¬ P.Bound := by
    intro hb
    rw [hp.attained] at hdrop
    exact hdrop.not_ge ((P.bound_iff hn).mp hb w hw hw')
  rw [Bodies.Bound, hunit, Real.one_rpow, div_one] at hfail
  refine ⟨lt_of_le_of_ne (hunit.symm.le.trans P.max_le.1) ?_,
    lt_of_le_of_ne (hunit.symm.le.trans P.max_le.2) ?_⟩
  · intro hk
    apply hfail
    rw [← hk, one_mul]
    rw [← hk, Real.one_rpow] at hbm
    exact hbm
  · intro hl
    apply hfail
    rw [← hl, mul_one, add_comm]
    rw [← hl, Real.one_rpow] at hbm
    exact hbm

/-- Nonvanishing in Lemma 3.3, for every balanced contact decomposition. -/
theorem Position.contacts_nonzero (h : Position P K L C) (hn : 0 < n)
    (G : Geometry) (hw : 1/2 < w) (hw' : w < 1) (hp : (G.data w).Minimizer w n P)
    (hdrop : (G.data w).D n < 1) (hc : Contacts K L C μ ν) (hc' : Contacts L K C ν μ) :
    μ ≠ 0 ∧ ν ≠ 0 := by
  obtain ⟨hk, hl⟩ := h.strict_volumes hn G hw hw' hp hdrop
  rw [← h.left] at hk
  rw [← h.right] at hl
  exact ⟨fun hμ => hl.not_ge (hc.volume_le_of_zero hn hμ),
    fun hν => hk.not_ge (hc'.volume_le_of_zero hn hν)⟩

end Dar.Competitor
