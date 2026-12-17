module

public import Dar.Rank
import PaperLib.Geometry.Convex.Homothetic

@[expose] public section

/-!
# From contact on a line to an optimal slab

Suppose the first contact measure is supported on the two normals ±u.
Enlarging the first body in every other direction leaves the first
variation bound unchanged. For any translate of the second body one
can choose the enlargement to contain its entire intersection with
the slab between the two supporting planes. No such intersection has
volume greater than one. At the given maximum position, inclusion
and equality of volumes then identify the intersection with the slab
cut of the second body.
-/

open MeasureTheory Set Convex
open scoped Pointwise RealInnerProductSpace

namespace Dar.Prism
open Competitor

variable {n j : ℕ} {K L C : ConvexBody (E n)} {μ ν : Measure (U n)} {u : U n}

/-- The closed slab of heights in [a,b] in direction u. -/
def band (u : U n) (a b : ℝ) : Set (E n) := {x | ⟪x, u.1⟫ ∈ Icc a b}

private theorem band_closed (u : U n) (a b : ℝ) : IsClosed (band u a b) :=
  isClosed_Icc.preimage (continuous_id.inner continuous_const)

private theorem band_convex (u : U n) (a b : ℝ) : Convex ℝ (band u a b) := by
  intro x hx y hy c d hc hd hcd
  change ⟪c • x + d • y, u.1⟫ ∈ Icc a b
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact convex_Icc a b (show ⟪x, u.1⟫ ∈ Icc a b from hx)
    (show ⟪y, u.1⟫ ∈ Icc a b from hy) hc hd hcd

private noncomputable def lower (K : ConvexBody (E n)) (u : U n) := -h K (-u)

private theorem mem_band {x : E n} :
    x ∈ band u (lower K u) (h K u) ↔ ⟪x, (-u).1⟫ ≤ h K (-u) ∧ ⟪x, u.1⟫ ≤ h K u := by
  change (-h K (-u) ≤ ⟪x, u.1⟫ ∧ _) ↔ (⟪x, -u.1⟫ ≤ h K (-u) ∧ _)
  rw [inner_neg_right, neg_le]

private theorem band_contains (K : ConvexBody (E n)) (u : U n) :
    (K : Set (E n)) ⊆ band u (lower K u) (h K u) := by
  intro x hx
  exact mem_band.mpr ⟨ConvexBody.inner_le_innerSupportFun _ hx,
    ConvexBody.inner_le_innerSupportFun _ hx⟩

private theorem support_pos (hK : 0 ∈ interior (K : Set (E n))) (u : U n) :
    0 < h K u := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  have hx : r • u.1 ∈ (K : Set (E n)) := hball (by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le,
      mem_sphere_zero_iff_norm.mp u.2, mul_one])
  have hle := K.inner_le_innerSupportFun u.1 hx
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.2,
    one_pow, mul_one] at hle
  exact hr.trans_le hle

-- The test replaces hK by max(hK,hZ). The intersection Z already
-- satisfies the two slab constraints, so this test vanishes at ±u.
private theorem enlarged_overlap (hn : 0 < n) (hc : Contacts K L C μ ν)
    (hs : μ.support ⊆ {u, -u}) (z : E n) (Z : ConvexBody (E n))
    (hz : (Z : Set (E n)) = (z +ᵥ (L : Set (E n))) ∩ band u (lower K u) (h K u)) :
    volume.real (Z : Set (E n)) ≤ 1 := by
  have := hc.finite
  have := hc.symm.finite
  let f : U n → ℝ := fun v => max 0 (h Z v - h K v)
  have hf : Continuous f := continuous_const.max
    ((continuous_innerSupportFun_sphere Z).sub (continuous_innerSupportFun_sphere K))
  have hzero (v : U n) (hv : v ∈ ({u, -u} : Set (U n))) : f v = 0 := by
    apply max_eq_left
    apply sub_nonpos.mpr
    apply ConvexBody.innerSupportFun_le_iff.mpr
    intro x hx
    have hband := mem_band.mp ((hz.subset (show x ∈ (Z : Set (E n)) from hx)).2)
    rcases (show v = u ∨ v = -u from hv) with rfl | rfl
    · exact hband.2
    · exact hband.1
  have hμ : (∫ v, f v ∂μ) = 0 := by
    have hzero' : f =ᵐ[μ] (fun _ => (0 : ℝ)) := by
      filter_upwards [Measure.support_mem_ae (μ := μ)] with v hv
      exact hzero v (hs hv)
    rw [integral_congr_ae hzero', integral_zero]
  have he : (Z : Set (E n)) = perturb K f 1 ∩ (z +ᵥ (L : Set (E n))) := by
    apply Subset.antisymm
    · intro x hx
      refine ⟨mem_wulffShape_iff.mpr ?_, (hz.subset hx).1⟩
      intro v
      rw [one_mul]
      exact (ConvexBody.inner_le_innerSupportFun _ hx).trans
        (by unfold f h; linarith only [le_max_right 0 (Z.innerSupportFun v.1 - K.innerSupportFun v.1)])
    · rintro x ⟨hx, hL⟩
      have hb (v : U n) (hv : v ∈ ({u, -u} : Set (U n))) : ⟪x, v.1⟫ ≤ h K v := by
        have ht : ⟪x, v.1⟫ ≤ h K v + 1 * f v := (mem_wulffShape_iff.mp hx) v
        simpa only [hzero v hv, mul_zero, add_zero] using ht
      exact hz.symm.subset ⟨hL, mem_band.mpr ⟨hb _ (by simp), hb _ (by simp)⟩⟩
  simpa only [hμ, zero_div, mul_zero, add_zero, one_pow] using overlap_majorant hn hc hf he

private theorem translated_band_bound (hn : 0 < n) (hc : Contacts K L C μ ν)
    (hs : μ.support ⊆ {u, -u}) (z : E n) :
    volume.real ((z +ᵥ (L : Set (E n))) ∩ band u (lower K u) (h K u)) ≤ 1 := by
  rcases ((z +ᵥ (L : Set (E n))) ∩ band u (lower K u) (h K u)).eq_empty_or_nonempty with he | hne
  · rw [he, measureReal_empty]
    exact zero_le_one
  let Z : ConvexBody (E n) :=
    ⟨_, (L.convex.vadd z).inter (band_convex _ _ _),
      (L.isCompact.vadd z).inter_right (band_closed _ _ _), hne⟩
  exact enlarged_overlap hn hc hs z Z rfl

private theorem move_band (u : U n) (a b t : ℝ) :
    ((a - t) • u.1) +ᵥ band u t (t + (b - a)) = band u a b := by
  have h (x : E n) : x ∈ band u t (t + (b - a)) ↔ (a - t) • u.1 + x ∈ band u a b := by
    simp only [band, mem_ofPred_eq, Set.mem_Icc, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.2, one_pow, mul_one]
    constructor <;> rintro ⟨hx, hy⟩ <;> constructor <;> linarith
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (h y).mp hy
  · intro hx
    refine ⟨x - (a - t) • u.1, (h _).mpr ?_, add_sub_cancel _ _⟩
    rwa [add_sub_cancel]

/-- A first contact measure on a line forces the entire part of L
between the two support planes of K to lie in K. No translate of
this slab captures more volume. -/
theorem slab_of_contacts (hn : 0 < n) (hc : Contacts K L C μ ν)
    (hi : (C : Set (E n)) = (K : Set (E n)) ∩ (L : Set (E n)))
    (hs : μ.support ⊆ {u, -u}) :
    ∃ a b : ℝ, a < b ∧ (K : Set (E n)) ⊆ band u a b ∧
      (C : Set (E n)) = (L : Set (E n)) ∩ band u a b ∧
      ∀ t : ℝ, volume.real ((L : Set (E n)) ∩ band u t (t + (b - a))) ≤ 1 := by
  have hK := hc.inside
  rw [hi, interior_inter] at hK
  refine ⟨lower K u, h K u, (neg_neg_of_pos (support_pos hK.1 (-u))).trans (support_pos hK.1 u),
    band_contains K u, ?_, ?_⟩
  · have hvol := translated_band_bound hn hc hs 0
    rw [zero_vadd] at hvol
    refine PaperLib.Convex.eq_of_subset_of_volume_real_le C.isCompact.isClosed
      (L.convex.inter (band_convex _ _ _)) ⟨0, hc.inside⟩ ?_
      (L.isCompact.isBounded.subset inter_subset_left) (hvol.trans_eq hc.unit.symm)
    rw [hi]
    exact fun _ hx => ⟨hx.2, band_contains K u hx.1⟩
  · intro t
    let z := (lower K u - t) • u.1
    rw [Measure.real, ← measure_vadd volume z, vadd_set_inter, show
      z +ᵥ band u t (t + (h K u - lower K u)) = _ from move_band u (lower K u) (h K u) t]
    exact translated_band_bound hn hc hs z

end Dar.Prism
