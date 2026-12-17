module

public import Dar.GraphSegment
public import Dar.SiteAssembly
public import Dar.ChartAssembly
public import Dar.ChartMean

@[expose] public section

/-!
# The curvature comparison for Minkowski sums

For the positive exterior degrees, disintegration in a common
section chart gives the geometric mean inequality. The affine
inverse required by the integral inequality follows by comparing
the rescaled sections. The scalar case and the facet normals are
covered by the separate arguments in the chart theorem.
-/

open Set

namespace Dar.Boundary

variable {n : ℕ} [NeZero n] {w : ℝ}

theorem common_charts (hn : 2 ≤ n) (hw : w ∈ Ioo (0:ℝ) 1) : CommonCharts n w :=
  Chart.LocalCharts.common (Chart.MidpointInput.localCharts (Chart.midpoint_input n) w) hn hw

theorem curvature_mean (hn : 2 ≤ n) (hw : w ∈ Ioo (0:ℝ) 1) : CommonMean n w :=
  CommonCharts.mean (common_charts hn hw) hw

theorem sum_lower (hn : 2 ≤ n) (hw : 1/2 < w) (hw' : w < 1) : SumLower n w :=
  CommonMean.lower (curvature_mean hn ⟨by linarith,hw'⟩) hn hw hw'

end Dar.Boundary
