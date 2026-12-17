module

public import Dar.FacetChart
public import Dar.ScalarChart

@[expose] public section

/-!
# From section charts to the lower comparison

Brunn–Minkowski handles degree zero. In positive degree the forms
vanish at the endpoints on common facets. On all other faces use
the comparison of marginals on the common section chart.
-/

open MeasureTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Boundary
open Competitor

variable {n : ℕ} [NeZero n] {w : ℝ}

theorem CommonCharts.mean (h : CommonCharts n w) (hw : w ∈ Ioo (0:ℝ) 1) :
    CommonMean n w := by
  intro K L A B s t hi hj hs he ht hf hl hm η _ ha hb hc k r hkr hr X Y D hx hy hd
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact mean_degree_zero hw hr (by omega) hi hj ha hb hc hx hy hd
  have hn : 2 ≤ n := by omega
  have hh := h hi hj hs he ht hf hl hm ha hb hc hkr hr hk hx hy hd
  have hg := onChart_facet (w := w) (r := r) hn hi hj hs he ht hf hl hm ha hb hc hk hx hy hd
  filter_upwards [hh,hg] with u hu hu'
  exact (Classical.byCases hu' hu).mean hw

theorem CommonCharts.lower (h : CommonCharts n w) (hn : 2 ≤ n)
    (hw : 1/2 < w) (hw' : w < 1) : SumLower n w :=
  CommonMean.lower (h.mean ⟨by linarith,hw'⟩) hn hw hw'

end Dar.Boundary
