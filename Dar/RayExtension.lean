module

public import Dar.GaugeHessian

@[expose] public section

/-!
# Lipschitz extension of a degree-zero map away from the origin

Outside a fixed gauge sublevel the radial projection is uniformly
Lipschitz. Extension from that set leaves the values on every larger
ray and their derivatives unchanged.
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory Filter Metric
open scoped RealInnerProductSpace Pointwise NNReal Topology

namespace Dar.Boundary.Smoothing
open Competitor

noncomputable section

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {x : E n}
  {r s t : ℝ} {Γ v : E n → E n} {M : ℝ≥0}

omit [NeZero n] in
theorem ray_lift (hi : (0:E n) ∈ interior (K : Set (E n))) (hr : 0 < r)
    (hv : LipschitzWith M v) :
    ∃ Γ : E n → E n, (∃ C, LipschitzWith C Γ) ∧
      ∀ y, r < gauge (K : Set (E n)) y → Γ y = v (radial K y) := by
  obtain ⟨R,hR⟩ := K.isCompact.isBounded.exists_norm_le
  obtain ⟨d,hd⟩ := K.convex.lipschitz_gauge (mem_interior_iff_mem_nhds.mp hi)
  let q := gauge (K : Set (E n))
  let L : ℝ≥0 := ⟨(1 + d * ‖R‖) / r, by positivity⟩
  have hl : LipschitzOnWith L (radial K) {y | r < q y} := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    have ha₀ : a ≠ 0 := by
      intro ea
      have h : 0 < q a := hr.trans ha
      simp [ea,q] at h
    have hb₀ : b ≠ 0 := by
      intro eb
      have h : 0 < q b := hr.trans hb
      simp [eb,q] at h
    have hq : ‖q a-q b‖ ≤ d * dist a b := by rw [←dist_eq_norm]; exact hd.dist_le_mul a b
    have hR' := (hR _ (K.isClosed.frontier_subset (radial_mem_frontier hi hb₀))).trans
      (Real.le_norm_self R)
    change _ ≤ (1 + d * ‖R‖) / r * _
    rw [div_mul_eq_mul_div,le_div_iff₀ hr,mul_comm]
    refine (mul_le_mul_of_nonneg_right (show r ≤ q a from le_of_lt ha) dist_nonneg).trans ?_
    rw [dist_eq_norm,← Real.norm_of_nonneg (show 0 ≤ q a from gauge_nonneg _),← norm_smul,
      smul_sub,show q a • radial K a = a from gauge_radial hi ha₀,add_mul,one_mul]
    have he : a - q a • radial K b = (a-b) - (q a-q b) • radial K b := by
      rw [sub_smul,show q b • radial K b = b from gauge_radial hi hb₀]
      abel
    rw [he]
    refine (norm_sub_le _ _).trans (add_le_add (le_of_eq (dist_eq_norm a b).symm) ?_)
    rw [norm_smul,mul_right_comm (d : ℝ)]
    exact mul_le_mul hq hR' (norm_nonneg _) (by positivity)
  obtain ⟨ψ,hψ,he⟩ := hl.extend_finite_dimension
  exact ⟨v ∘ ψ,⟨_,hv.comp hψ⟩,fun y hy => congrArg v (he hy).symm⟩

end
end Dar.Boundary.Smoothing
