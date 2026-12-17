module

public import Dar.ChartWeights

@[expose] public section

open Set MeasureTheory ConvexBody
open scoped Pointwise ENNReal

namespace Dar.Boundary.Chart
open Competitor Perturbed

variable {n j : ℕ} {a b : ℝ}

/-!
# Log concavity in the section parameters

This inequality is applied to a countable family of parameters on
the common patch. The two endpoint densities must be positive.
-/

theorem chart_concave (hj : 2 ≤ j) {η : Measure (U n)} [IsFiniteMeasure η]
    {A : Set (U n)} (ha : MeasurableSet A)
    (φ : U n → U j) (hφ : Measurable φ) (hi : InjOn φ A)
    {K L : ConvexBody (E j)} (hk : (interior (K : Set (E j))).Nonempty)
    (hl : (interior (L : Set (E j))).Nonempty)
    (ha₀ : 0 < a) (hb₀ : 0 < b) (hab : a+b=1)
    {f g l : U n → ℝ} (hf : Measurable f) (hg : Measurable g) (hl' : Measurable l)
    (hnf : ∀ u, 0 ≤ f u) (hng : ∀ u, 0 ≤ g u) (hnl : ∀ u, 0 ≤ l u)
    (hf' : ChartRep η φ A (areaMeasure (j-1) K) f)
    (hg' : ChartRep η φ A (areaMeasure (j-1) L) g)
    (hl'' : ChartRep η φ A (areaMeasure (j-1) (a • K + b • L)) l) :
    ∀ᵐ u ∂η, u ∈ A → 0 < f u → 0 < g u →
      a*Real.log (f u) + b*Real.log (g u) ≤ Real.log (l u) := by
  let M := a • K + b • L
  let Z := surface K + surface L + surface M
  have hZ : IsFiniteMeasure Z := by unfold Z; infer_instance
  have hx : areaMeasure (j-1) K ≤ Z := (Measure.le_add_right le_rfl).trans
    (Measure.le_add_right le_rfl)
  have hy : areaMeasure (j-1) L ≤ Z := (Measure.le_add_left le_rfl).trans
    (Measure.le_add_right le_rfl)
  have hz : areaMeasure (j-1) M ≤ Z := Measure.le_add_left le_rfl
  have hs := surface_log hj hk hl ha₀ hb₀ hab (hf'.ac ha hφ hi hx)
    (hg'.ac ha hφ hi hy) (hl''.ac ha hφ hi hz)
  have hle : (η.restrict A).map φ ≤ completion η φ A Z := Measure.le_add_right le_rfl
  have hm := ae_of_ae_map hφ.aemeasurable ((Measure.absolutelyContinuous_of_le hle).ae_le hs)
  apply (ae_restrict_iff' ha).mp
  filter_upwards [hm,hf'.deriv ha hφ hi hx hf hnf,hg'.deriv ha hφ hi hy hg hng,
    hl''.deriv ha hφ hi hz hl' hnl] with u hu h₁ h₂ h₃
  simpa only [dens,surface,M,h₁,h₂,h₃] using hu

end Dar.Boundary.Chart
