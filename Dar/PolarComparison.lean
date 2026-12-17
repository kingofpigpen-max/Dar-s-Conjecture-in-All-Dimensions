module

public import Dar.PolarBounds
public import Dar.PolarSurface

@[expose] public section

/-!
# From surface area to Monge–Ampère measure

For the potentials h²/2 the angular comparison suffices, since the
radial factors of the Monge–Ampère measures agree.
-/

open MeasureTheory Set Metric ConvexBody Convex TauCeti Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Rolling
open Competitor

variable {n : ℕ} {K : ConvexBody (E n)}

theorem compare_MA {Z : ConvexBody (E n)} {c : ℝ} (hn : 2 ≤ n)
    (hK : (0 : E n) ∈ interior (K : Set (E n))) (hZ : (0 : E n) ∈ interior (Z : Set (E n)))
    (hc : 0 < c) (h : ENNReal.ofReal c • areaMeasure (n-1) Z ≤ areaMeasure (n-1) K) :
    ∃ d : ℝ, 0 < d ∧
      ENNReal.ofReal d • mongeAmpereMeasure volume (fun x => (F Z x : EReal)) ≤
        mongeAmpereMeasure volume (fun x => (F K x : EReal)) := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  exact angular_compare_aux hK hZ hc h (fun _ hx => angular_surface hn hx)

end Dar.Rolling
