module

public import Dar.FormNormalPatch
public import Dar.FormGraphApprox

@[expose] public section

/-!
# Spherical regularization from the patch estimates

All charts are used with the same sequence of radii. Their
commutator constants are simply added.
-/

open Module Metric Filter TauCeti Set MeasureTheory TopologicalSpace
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Dar.Forms.Projective.Pole

open Vanishing

noncomputable section

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {n k : ℕ} [Fact (finrank ℝ W = n+1+1)]
  {o : Orientation ℝ W (Fin (n+1+1))} {H Z : W → ℝ} {t p : ℝ} {e : Plane n}
  {A : Opens (RadialSphere W)} (U : ChartCover o (Z-H) (H + p • (Z-H)) t e)
  (hH : Support H) (hZ : Support Z) (hs : SmoothAway H) (hz : SmoothAway Z)
  (ht : 0 < t) (hA : ∀ u, 0 < onSphere (Z-H) u → u ∈ A) (hp : p ∈ Icc (0 : ℝ) 1)
  (φ : ContDiffBump (0 : Plane n))

local notation "X" => integralSpace o k hH hZ hp ht
local notation "S" => exactCutoffs (n := n) k hH hZ ht hA
local notation "Y" => testSpace o hH hZ hp ht S

namespace ChartCover

set_option maxHeartbeats 1700000 in
include hs hz in
theorem kernel_of_estimates (h : ∀ i, U.Estimate hH hZ ht hA hp φ k i) :
    Nonempty ((X).CoreKernel Y (domain o S H Z p t) (testAdjoint hH hZ ht hA hp o k)) := by
  obtain ⟨D⟩ := U.extensions_exists hH hZ hs hz ht hp k
  exact (X).kernel_of_patches Y (testAdjoint hH hZ ht hA hp o k) (domain o S H Z p t)
    (fun i => U.patch φ i k) h (fun _ hr => D.regularize φ hr)
    (fun _ hr => D.regularize_embed φ hr) (fun _ hr => D.regularize_domain hs hz φ hr hA)
    (fun _ hr => D.regularize_continuous hs hz φ hr)
    (fun _ hr => D.regularize_limit hs hz φ hr)

variable [NeZero n]

set_option maxHeartbeats 900000 in
include hs hz in
theorem smoothing_of_estimates (hg : ∀ u, onSphere (Z-H) u = t → GoodLevel o H Z p u)
    (h : ∀ i, U.Estimate hH hZ ht hA hp φ k i) :
    Nonempty (normalSystem o k hH hZ ht hA hp hg).Smoothing := by
  obtain ⟨J⟩ := U.kernel_of_estimates hH hZ hs hz ht hA hp φ h
  exact ⟨J.smoothing X Y (domain o S H Z p t) (testAdjoint hH hZ ht hA hp o k)
    (fun _ _ hm y => operator_parts o S hH hZ hp ht hg hm y)⟩

end ChartCover

end

end Dar.Forms.Projective.Pole
