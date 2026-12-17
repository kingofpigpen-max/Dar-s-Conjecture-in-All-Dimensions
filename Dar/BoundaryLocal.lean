module

public import Dar.BoundaryCut
public import Dar.Perturbed
public import Dar.CutPairs

@[expose] public section

/-!
# Local upper bounds for the displacement of a supporting plane

A scalar majorant near each boundary point suffices for the variation
argument. Working with these majorants avoids a measurable choice of
points in the moving supporting faces.
-/

open MeasureTheory Set Metric ConvexBody Convex TauCeti Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary
open Competitor

variable {n : ℕ} [NeZero n] {K L : ConvexBody (E n)}

open Cut Perturbed
variable {W : ConvexBody (E n)} {δ : ℝ} {f : U n × E n → ℝ}

def Major (K W : ConvexBody (E n)) (δ : ℝ) (f : U n × E n → ℝ) : Prop :=
  ∀ᵐ z ∂joint K, ∀ y ∈ W, dist y z.2 < δ → ⟪y,z.1.val⟫ - h K z.1 ≤ f z

def LocalBound (K W : ConvexBody (E n)) (δ : ℝ) : Prop :=
  ∀ f : U n × E n → ℝ, Integrable f (joint K) → Major K W δ f →
    (n:ℝ) * volume.real (K : Set (E n)) * (v W / v K - 1) ≤ ∫ z, f z ∂joint K

theorem joint_mem (hn : 2 ≤ n) (hK : (interior (K : Set (E n))).Nonempty) :
    ∀ᵐ z ∂joint K, z.2 ∈ (K : Set (E n)) := by
  rw [joint,ae_map_iff (ae_pair hn hK) (measurable_snd K.isClosed.measurableSet)]
  filter_upwards [ae_frontier K] with x hx
  exact (normal_spec hK hx).mem

private theorem integral_support (hn : 2 ≤ n)
    (hK : (interior (K : Set (E n))).Nonempty) (L : ConvexBody (E n)) :
    Integrable (fun z => h L z.1) (joint K) ∧
      (∫ z, h L z.1 ∂joint K) = (n : ℝ) * first K L := by
  have hp : 0 < n := by omega
  have hc : Continuous (h L) := continuous_innerSupportFun_sphere L
  have := joint_finite hn hK
  constructor
  · have hi : Integrable (h L) ((joint K).map Prod.fst) :=
      hc.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
    exact hi.comp_measurable measurable_fst
  · rw [first_eq_pair hp,Dual.pair,← joint_fst hn hK,integral_map
      measurable_fst.aemeasurable hc.aestronglyMeasurable,mul_inv_cancel_left₀
        (Nat.cast_ne_zero.mpr hp.ne')]

theorem local_small (hn : 2 ≤ n) (hK : (interior (K : Set (E n))).Nonempty)
    (hd : Metric.diam (K : Set (E n)) ≤ δ/2) (hw : dist W K < δ/2) : LocalBound K W δ := by
  intro f hf hmaj
  obtain ⟨hw₁,hw₂⟩ := integral_support hn hK W
  obtain ⟨hk₁,hk₂⟩ := integral_support hn hK K
  have hp : 0 < n := by omega
  have hm : (fun z : U n × E n => h W z.1 - h K z.1) ≤ᵐ[joint K] f := by
    filter_upwards [joint_mem hn hK,hmaj] with z hz hzr
    obtain ⟨y,hy,he⟩ := W.exists_mem_inner_eq_innerSupportFun z.1.val
    obtain ⟨x,hx,hxy⟩ := exists_dist_lt_of_hausdorffDist_lt
      (show y ∈ (W : Set (E n)) from hy) (t := (K : Set (E n)))
      (show hausdorffDist _ _ < δ/2 by rw [hausdorffDist_coe]; exact hw) hausdorffEDist_ne_top
    have hdist := (dist_le_diam_of_mem K.isCompact.isBounded hx hz).trans hd
    have hg := hzr y hy ((dist_triangle y x z.2).trans_lt (by linarith))
    rw [he] at hg
    exact hg
  apply le_trans _ (integral_mono_ae (hw₁.sub hk₁) hf hm)
  simp only [Pi.sub_apply]
  rw [integral_sub hw₁ hk₁,hw₂,hk₂,first_self hp,← v_pow hp]
  have he : v K ^ n * (v W / v K) = v K ^ (n-1) * v W := by
    rw [show v K ^ n = v K ^ (n-1) * v K from
      (congrArg (fun m : ℕ => v K ^ m) (Nat.sub_add_cancel hp).symm).trans (pow_succ _ _)]
    rw [mul_assoc,mul_div_cancel₀ _ (v_pos hK).ne']
  have hl := mul_le_mul_of_nonneg_left (minkowski hn K W) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  rw [mul_sub,mul_one,mul_assoc (n:ℝ),he]
  linarith

end Dar.Boundary
