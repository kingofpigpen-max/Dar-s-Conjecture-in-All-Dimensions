module

public import Dar.CurvatureFaces

@[expose] public section

/-!
# Upper bound for the conditional curvature of the parallel sum

At almost every source point of the sum measure, the two conditional
expectations control the shape operator in every exterior degree.
The bound by the geometric mean is taken after averaging on each
face and before disintegration over the normal.
-/

open MeasureTheory ProbabilityTheory Set ConvexBody
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Dar.Boundary
open Competitor Perturbed Coupling

namespace RegularPair
variable {n k : ℕ} [NeZero n] {w ε : ℝ} {K₀ L₀ K L Y : ConvexBody (E n)}
    {s t : ℝ} (P : RegularPair w ε K₀ L₀)

variable (D : Decomposition P.label P.ΛK P.ΛL P.ΛD P.τK P.τL)

theorem curvature_sum_bound (hn : 2 ≤ n) (hw : w ∈ Ioo (0 : ℝ) 1)
    (hε : 0 < ε) (hs : 0 < s) (he : P.K = K+s • unitBall n)
    (ht : 0 < t) (hf : P.L = L+t • unitBall n) (k : ℕ) :
    ∀ᵐ i ∂P.ΛD, ∀ v : Blade n k,
      let a := fun z => ∫ j, ⟪curvature K k (P.label j).2 z,z⟫ ∂D.sumLeft i
      let b := fun z => ∫ j, ⟪curvature L k (P.label j).2 z,z⟫ ∂D.sumRight i
      let q := ⟪curvature (P.K+P.L) k
        ((P.label i).2 + σ ε (P.K+P.L) • (P.label i).1.val) v,v⟫
      q ≤ a v ∧ q ≤ b v ∧ q ≤ (c w)^k * GeometricMean.mean (1-w) a b v := by
  have hσ : 0 < σ ε (P.K+P.L) := by
    cases n with
    | zero => omega
    | succ j => exact mul_pos (sq_pos_of_pos hε) (width_pos (by omega) P.minimum.toNormalized)
  have h₁ := P.conditional_cost hn ⟨0,P.originK⟩ hs he k (P.map_τK hn)
    ((Measure.le_add_left le_rfl).trans D.boundLeft) (P.sum_left_face D hn)
  have h₂ := P.conditional_cost hn ⟨0,P.originL⟩ ht hf k (P.map_τL hn)
    ((Measure.le_add_left le_rfl).trans D.boundRight) (P.sum_right_face D hn)
  filter_upwards [P.gauss_ae_sum hn hσ,P.source_sum hn,P.sum_means D hn,h₁,h₂]
    with i hd hsrc hmeans ha hb
  intro v
  obtain ⟨hx,hy,hsum⟩ := hmeans
  have hu := hsrc.2
  rw [← hsum] at hu hd
  have h := curvature_sum hσ hu hd hx.1 hy.1 ha.1 hb.1 hw v
  dsimp only at h ⊢
  rw [hsum,funext ha.2,funext hb.2,ha.2 v,hb.2 v] at h
  exact h

end RegularPair
end Dar.Boundary
