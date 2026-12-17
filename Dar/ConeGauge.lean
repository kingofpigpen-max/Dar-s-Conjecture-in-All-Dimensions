module

public import Dar.ConeRadial
public import Dar.ConeDet

@[expose] public section

/-!
# The derivative of the gauge for a parallel body

At a nonzero point a, the derivative of the gauge is the supporting
covector at the boundary point on the same ray, normalized to take the
value one there. Continuity of the normal supplies the first-order error
estimate directly from the two supporting inequalities.
-/

open Set ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise
namespace Dar.Boundary
open Competitor

variable {n : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {a b x : E n} {s : ℝ}

theorem normal_inner_pos (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hx : x ∈ frontier (K : Set (E n))) : 0 < ⟪(normal K x).val,x⟫ := by
  have he : ⟪x,(normal K x).val⟫ = h K (normal K x) :=
    (mem_bundle_iff.mpr (normal_spec ⟨0,hi⟩ hx)).2
  have h₀ := interior_lt_h hi (normal K x)
  rwa [inner_zero_left,←he,real_inner_comm] at h₀

theorem normal_on_ray (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) (ha : a ≠ 0) :
    ContinuousAt (fun b => (normal K (radial K b)).val) a := by
  have hm (b : E n) (hb : b ≠ 0) : (normal K (radial K b),radial K b) ∈ bundle (Y+s • unitBall n) :=
    he ▸ mem_bundle_iff.mpr (normal_spec ⟨0,hi⟩ (radial_mem_frontier hi hb))
  have hc : ContinuousAt (rollingNormal Y s ∘ radial K) a :=
    (rollingNormal_lipschitz Y s).continuous.continuousAt.comp (radial_continuousAt hi ha)
  apply hc.congr
  filter_upwards [eventually_ne_nhds ha] with b hb
  exact rollingNormal_eq hs (hm b hb)

/-- The support covector associated to the ray through a. -/
noncomputable def coneCovector (K : ConvexBody (E n)) (a : E n) : E n →L[ℝ] ℝ :=
  (⟪(normal K (radial K a)).val,radial K a⟫)⁻¹ • innerSL ℝ (normal K (radial K a)).val

theorem coneCovector_continuousAt (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) (ha : a ≠ 0) :
    ContinuousAt (coneCovector K) a := by
  have hn := normal_on_ray hi hs he ha
  exact ((hn.inner (𝕜 := ℝ) (radial_continuousAt hi ha)).inv₀
    (normal_inner_pos hi (radial_mem_frontier hi ha)).ne').smul
      ((innerSL ℝ).continuous.continuousAt.comp hn)

theorem coneCovector_radial (hi : (0 : E n) ∈ interior (K : Set (E n))) (ha : a ≠ 0) :
    coneCovector K a (radial K a) = 1 :=
  inv_mul_cancel₀ (normal_inner_pos hi (radial_mem_frontier hi ha)).ne'

omit [NeZero n] in
theorem gauge_radial (hi : (0 : E n) ∈ interior (K : Set (E n))) (ha : a ≠ 0) :
    gauge (K : Set (E n)) a • radial K a = a :=
  smul_inv_smul₀ (radial_gauge_pos hi ha).ne' _

theorem coneCovector_le (hi : (0 : E n) ∈ interior (K : Set (E n))) (ha : a ≠ 0) (hb : b ≠ 0) :
    coneCovector K a (b-a) ≤ gauge (K : Set (E n)) b - gauge (K : Set (E n)) a := by
  have hm := (normal_spec ⟨0,hi⟩ (radial_mem_frontier hi ha)).inner_le
    (K.isClosed.frontier_subset (radial_mem_frontier hi hb))
  have hc : coneCovector K a (radial K b) ≤ 1 := by
    change (⟪(normal K (radial K a)).val,radial K a⟫)⁻¹ *
      ⟪(normal K (radial K a)).val,radial K b⟫ ≤ 1
    rwa [inv_mul_le_iff₀ (normal_inner_pos hi (radial_mem_frontier hi ha)),mul_one]
  have hl := mul_le_of_le_one_right (radial_gauge_pos hi hb).le hc
  rw [←smul_eq_mul,←map_smul,gauge_radial hi hb] at hl
  rw [map_sub]
  apply sub_le_sub hl
  conv_rhs => arg 2; rw [←gauge_radial hi ha]
  rw [map_smul,coneCovector_radial hi ha,smul_eq_mul,mul_one]

theorem hasFDerivAt_gauge_parallel (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) (ha : a ≠ 0) :
    HasFDerivAt (gauge (K : Set (E n))) (coneCovector K a) a := by
  refine hasFDerivAt_iff_isLittleO.mpr (Asymptotics.IsLittleO.of_bound ?_)
  intro ε hε
  filter_upwards [eventually_ne_nhds ha,(coneCovector_continuousAt hi hs he ha).tendsto.eventually
    (Metric.ball_mem_nhds _ hε)] with b hb hd
  rw [dist_eq_norm] at hd
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (coneCovector_le hi ha hb))]
  have h := coneCovector_le hi hb ha
  rw [←neg_sub b a,map_neg] at h
  refine le_trans ?_ (((coneCovector K b-coneCovector K a).le_opNorm (b-a)).trans
    (mul_le_mul_of_nonneg_right hd.le (norm_nonneg _)))
  rw [_root_.sub_apply]
  apply le_trans _ (Real.le_norm_self _)
  linarith only [h]

end Dar.Boundary
