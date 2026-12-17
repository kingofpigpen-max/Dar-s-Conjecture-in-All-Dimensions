module

public import Dar.FormWeightSum

@[expose] public section

/-!
# From convergence in a chart to convergence in energy

A lower bound for restriction on a linear space of localized
fields continues to hold against a limit of such fields.
-/

open Module Metric Filter TauCeti Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms

noncomputable section

theorem EnergySpace.local_tendsto {A Y : Type*} [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Q : A → ℝ}
    (X : EnergySpace A Q) (R : X.Space →L[ℝ] Y) (S : Submodule ℝ A)
    (h : ∃ C, 0 < C ∧ ∀ a ∈ S, Q a ≤ C * ‖R (X.embed a)‖^2)
    {ι : Type*} {l : Filter ι} {f : ι → A} {y : X.Space}
    (hf : ∀ i, f i ∈ S) (hy : y ∈ closure (X.embed '' S))
    (hl : Tendsto (fun i => R (X.embed (f i))) l (𝓝 (R y))) :
    Tendsto (fun i => X.embed (f i)) l (𝓝 y) := by
  obtain ⟨C,hC,h⟩ := h
  rw [tendsto_iff_dist_tendsto_zero] at hl ⊢
  have h' := hl.const_mul (Real.sqrt C)
  rw [mul_zero] at h'
  refine squeeze_zero (fun i => dist_nonneg) (fun i => ?_) h'
  suffices closure (X.embed '' S) ⊆
      {z | dist (X.embed (f i)) z ≤ Real.sqrt C * dist (R (X.embed (f i))) (R z)} from
    this hy
  apply closure_minimal _ (isClosed_le (by fun_prop) (by fun_prop))
  rintro _ ⟨b,hb,rfl⟩
  change dist _ _ ≤ _
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt hC.le,X.action,← map_sub]
  exact h _ (S.sub_mem (hf i) hb)

namespace Projective.Pole.Fitted

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {n k : ℕ} [Fact (finrank ℝ W = n+1+1)]
  {o : Orientation ℝ W (Fin (n+1+1))} {u : sphere (0 : W) 1}
  {H Z : W → ℝ} {t p : ℝ} {e : Plane n}
  (A : Fitted o u (Z-H) (H + p • (Z-H)) t e) {K : Set (Plane n)}
  (hK : IsCompact K) (hi : K ⊆ A.D.target)
  (hH : Support H) (hZ : Support Z) (hs : SmoothAway H) (hz : SmoothAway Z)
  (ht : 0 < t) (hp : p ∈ Icc (0 : ℝ) 1)

include hs hz in
theorem transfer_limit {ι : Type*} {l : Filter ι} {f : ι → sections W n k}
    (hf : ∀ i, f i ∈ A.localized K (k+1)) :
    let X := integralSpace o k hH hZ hp ht
    ∀ (R : X.Space →L[ℝ] Lp (Form (Plane n) (k+1)) 2 (A.localMeasure K)),
    (∀ a : sections W n k, R (X.embed a) = A.restrictField hK hi (k+1) a) →
    ∀ y ∈ closure (X.embed '' (A.localized K (k+1) : Set (fields W n (k+1)))),
    Tendsto (fun i => R (X.embed (f i))) l (𝓝 (R y)) →
    Tendsto (fun i => X.embed (f i)) l (𝓝 y) := by
  intro X R hR y hy hl
  obtain ⟨C,hC,h⟩ := A.reverse_bound hK hi (hH.difference hZ) (hH.segment hZ hp)
    (hs.difference hz) (hs.segment hz p) ht (k+1)
  refine X.local_tendsto R (A.localized K (k+1)) ⟨C,hC,fun a ha => ?_⟩ hf hy hl
  rw [hR]
  rw [← fieldIntegral_self o ht hH hZ]
  exact h a ha

end Projective.Pole.Fitted

end

end Dar.Forms
