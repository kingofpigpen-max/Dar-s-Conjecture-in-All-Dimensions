module

public import Dar.ChartGenerators

@[expose] public section

open Set MeasureTheory ConvexBody Module
open scoped Pointwise

namespace Dar.Boundary.Chart
open Competitor

variable {n k r : ℕ} {w x y a b s t : ℝ} {K L A B Y Z : ConvexBody (E n)}

/-!
# From one site on a segment to the comparison of curvature measures

Represent the two given bodies as positive multiples of interior
members of the same segment. Their sum is a third member. The
curvature densities of the two members have reciprocal scale factors
which cancel in the comparison.
-/

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

private theorem cancel_scale (h : 0 < a) (r : ℕ) (X : CurvatureOp n k) :
    a^r • (a^r)⁻¹ • X = X := by
  apply ContinuousLinearMap.ext
  intro v
  change a^r • (a^r)⁻¹ • (X v) = X v
  exact smul_inv_smul₀ (pow_ne_zero r h.ne') _

theorem LocalCharts.common [NeZero n] (h : LocalCharts n w) (hn : 2 ≤ n)
    (hw : w ∈ Ioo (0:ℝ) 1) : CommonCharts n w := by
  intro K L A B s t hi hj hs he ht hf hl hm η _ _ _ hc k r hkr hr hk X V D hX hV hD
  obtain ⟨P,Q,Y,Z,a,b,x,y,ha,hP,hb,hQ,hx,hxy,hy,h₁,h₂⟩ :=
    section_family hw hs he ht hf hl hm
  change K = (1-w) • blend P Q x at h₁
  change L = w • blend P Q y at h₂
  have hw' := sub_pos.mpr hw.2
  have hz : (1-w)*x+w*y ∈ Ioo (0:ℝ) 1 :=
    convex_Ioo _ _ (show x ∈ Ioo (0:ℝ) 1 from ⟨hx,hxy.trans hy⟩)
      (show y ∈ Ioo (0:ℝ) 1 from ⟨hx.trans hxy,hy⟩) hw'.le hw.1.le (by ring)
  have h₃ : K+L = blend P Q ((1-w)*x+w*y) := by
    rw [h₁,h₂,blend_pair P Q hw ⟨hx,hxy.trans hy⟩ ⟨hx.trans hxy,hy⟩]
  have hPQ : P+Q = (Y+Q)+a • unitBall n := by rw [hP,add_right_comm]
  have hη := blend_reference hn hz (parallel_interior ha hPQ) (h₃ ▸ hc)
  have hsum : blend P Q ((1-w)*x+w*y) = (A+L)+s • unitBall n := by
    rw [← h₃,he,add_right_comm]
  rw [h₃] at hD
  have hX' := CurvatureDensity.unscale hX hn hkr hi hw' h₁
  have hV' := CurvatureDensity.unscale hV hn hkr hj hw.1 h₂
  have H : SiteLaw η P Q (fun u => OnChart w r (X u) (V u) (D u)) := by
    intro j _ hj' F S δ hS hfull
    have H := h hn hj' hw hS hfull ha hP hb hQ hx hxy hy hη hkr hr hk
      (mul_pos (inv_pos.mpr hw') hs) (scaled_parallel hs he hw' h₁)
      (mul_pos (inv_pos.mpr hw.1) ht) (scaled_parallel ht hf hw.1 h₂)
      hs hsum hX' hV' hD
    filter_upwards [H] with u hu hu'
    have hh := hu hu'
    rw [cancel_scale hw',cancel_scale hw.1] at hh
    exact hh
  filter_upwards [ae_of_site ha hPQ H] with u hu hdim
  rw [h₃,blend_direction P Q hz] at hdim
  exact hu hdim

end Dar.Boundary.Chart
