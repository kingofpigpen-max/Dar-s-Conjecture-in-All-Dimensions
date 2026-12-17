module

public import Dar.PerturbedBounds
public import Dar.PerturbedScale
public import Dar.CapCompact

@[expose] public section

/-!
# Compactness of translated pairs

The conditions on the intersection are closed for Hausdorff convergence.
A bound on the product of the two volume radii and a bound on the penalty
then put both bodies in a fixed compact set after a common translation.
-/

open MeasureTheory Set Filter Topology ConvexBody
open scoped Pointwise

namespace Dar.Perturbed
open Competitor

variable {n : ℕ} {K L K₀ L₀ : ConvexBody (E n)}

/-- The normalization passes to Hausdorff limits without an interior
assumption on the limit pair. -/
theorem Normalized.limit {X Y : ℕ → ConvexBody (E n)}
    (h : ∀ i, Normalized (X i) (Y i)) (hx : Tendsto X atTop (𝓝 K))
    (hy : Tendsto Y atTop (𝓝 L)) : Normalized K L := by
  constructor
  · exact tendsto_nhds_unique (Cut.tendsto_inter_volume hx hy)
      (tendsto_const_nhds.congr fun i => (h i).unit.symm)
  intro z
  rw [← coe_vadd]
  refine le_of_tendsto (Cut.tendsto_inter_volume hx (WidthFrame.translate_tendsto hy z)) ?_
  filter_upwards with i
  rw [coe_vadd]
  exact (h i).maximum z

theorem closed_normalized :
    IsClosed {p : ConvexBody (E n) × ConvexBody (E n) | Normalized p.1 p.2} := by
  apply IsSeqClosed.isClosed
  intro p x hp hx
  exact Normalized.limit (X := fun i => (p i).1) (Y := fun i => (p i).2) hp hx.fst_nhds hx.snd_nhds

theorem Normalized.common_point (h : Normalized K L) :
    ∃ x : E n, x ∈ K ∧ x ∈ L := by
  have hu := h.unit
  exact nonempty_iff_ne_empty.mpr (show (K : Set (E n)) ∩ L ≠ ∅ by
    intro he
    rw [he,measureReal_empty] at hu
    exact zero_ne_one hu)

private theorem one_radius (hn : 0 < n)
    (hK : (interior (K₀ : Set (E n))).Nonempty)
    {r : ℝ} (hr : 0 < r) (d : ℝ) :
    ∃ R : ℝ, ∀ X : ConvexBody (E n), r * (first K₀ X / v K₀ ^ (n-1)) ≤ d →
      ∀ x ∈ X, (↑(-x +ᵥ X) : Set (E n)) ⊆ Metric.closedBall (0 : E n) R := by
  obtain ⟨b,hb,h⟩ := coercive hn hK
  refine ⟨b * (d / r * v K₀ ^ (n-1)),?_⟩
  intro X hX x hx
  rw [coe_vadd]
  rintro _ ⟨y,hy,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  change ‖-x+y‖ ≤ _
  rw [add_comm,← sub_eq_add_neg]
  exact (h X y hy x hx).trans (mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (pow_pos (v_pos hK) _)).mp ((le_div_iff₀' hr).mpr hX)) hb.le)

/-- Uniform compactness modulo translations under a bound on the sum
of the two weighted mixed volumes. -/
theorem common_compact (hn : 0 < n) (hK : (interior (K₀ : Set (E n))).Nonempty)
    (hL : (interior (L₀ : Set (E n))).Nonempty) (d : ℝ) :
    ∃ S : Set (ConvexBody (E n) × ConvexBody (E n)), IsCompact S ∧
      ∀ X Y : ConvexBody (E n), Normalized X Y →
      J K₀ L₀ X Y + 2 * Real.sqrt (v X * v Y) ≤ d →
      ∃ z : E n, (z +ᵥ X,z +ᵥ Y) ∈ S := by
  have hr := weight_pos hK hL
  obtain ⟨R,hR⟩ := one_radius hn hK hr d
  obtain ⟨S,hS⟩ := one_radius hn hL (inv_pos.mpr hr) d
  refine ⟨_,(isCompact_setOf_subset (isCompact_closedBall (0 : E n) R)).prod
    (isCompact_setOf_subset (isCompact_closedBall (0 : E n) S)),?_⟩
  intro X Y hXY hd
  obtain ⟨x,hx,hy⟩ := hXY.common_point
  rw [J,sub_add_cancel] at hd
  exact ⟨-x,hR X (le_trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hr.le)
    (div_nonneg (first_nonneg _ _) (pow_nonneg (v_nonneg L₀) _)))) hd) x hx,
    hS Y (le_trans (le_add_of_nonneg_left (mul_nonneg hr.le
      (div_nonneg (first_nonneg _ _) (pow_nonneg (v_nonneg K₀) _)))) hd) x hy⟩

theorem v_mono (h : K ≤ L) : v K ≤ v L :=
  Real.rpow_le_rpow measureReal_nonneg
    (measureReal_mono h L.isCompact.measure_lt_top.ne) (by positivity)

theorem width_nonneg (D : ConvexBody (E n)) : 0 ≤ width D :=
  div_nonneg (first_nonneg _ _) measureReal_nonneg

theorem v_le_Z (ε : ℝ) (D : ConvexBody (E n)) : v D ≤ v (Z ε D) := by
  apply v_mono
  refine le_iff_forall_innerSupportFun_sphere_le.mpr fun u => ?_
  have hh := mul_nonneg (sq_nonneg ε) (width_nonneg D)
  rw [Z,innerSupportFun_add,innerSupportFun_smul (show 0 ≤ σ ε D from hh),innerSupportFun_unitBall]
  exact le_add_of_nonneg_right (mul_nonneg hh (norm_nonneg _))

end Dar.Perturbed
