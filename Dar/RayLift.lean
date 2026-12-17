module

public import Dar.RayProjection

@[expose] public section

/-!
# Pullback along the radial projection
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Metric exteriorPower
open scoped RealInnerProductSpace Pointwise NNReal Manifold Topology

namespace Dar.Boundary.Smoothing
open Competitor Vanishing

noncomputable section

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {x : E n}
  {r s t : ℝ} {Γ v : E n → E n} {M : ℝ≥0}

variable (hi : (0:E n) ∈ interior (K : Set (E n))) (hs : 0 < s)
  (he : K = Y+s • unitBall n) (hx : x ∈ frontier (K : Set (E n))) (ht : 0 < t)

omit [NeZero n] in
include hi hx ht in
theorem ray_local (hl : ∀ y, r < gauge (K : Set (E n)) y → Γ y = v (Boundary.radial K y))
    (hr : r < t) : Γ =ᶠ[𝓝 (t • x)] v ∘ Boundary.radial K := by
  have hc := continuous_gauge K.convex (mem_interior_iff_mem_nhds.mp hi)
  have hr' : r < gauge (K : Set (E n)) (t • x) := by rwa [gauge_ray hi hx ht]
  filter_upwards [hc.continuousAt.eventually (Ioi_mem_nhds hr')] with y hy using hl y hy

variable (hp : Γ =ᶠ[𝓝 (t • x)] v ∘ Boundary.radial K)
  (hdv : DifferentiableAt ℝ v x)

include hi hs he hx ht hp hdv in
theorem ray_diff : DifferentiableAt ℝ Γ (t • x) := by
  have hd : DifferentiableAt ℝ v (Boundary.radial K (t • x)) := by
    rwa [radial_smul K x ht,radial_fixed hi hx]
  exact (hd.comp _ (ray_derivative hi hs he hx ht).1).congr_of_eventuallyEq hp

variable [Fact (finrank ℝ (E n) = n-1+1)] {A : Opens (U n)}

include hi hs he hx ht hp hdv in
theorem ray_pull (a : A) (η : closedForms (𝓡 (n-1)) A k)
    {u : U n} (hu : u ∈ A) (hv : u.val = v x) (w : Fin k → E n) :
    Gibbs.weakPull Γ (pull a η) (t • x) w =
      ⟪normalVector η u,exteriorPower.map k (fderiv ℝ v x).toLinearMap
        (ιMulti ℝ k (fderiv ℝ (Boundary.radial K) (t • x) ∘ w))⟫ := by
  have hd : DifferentiableAt ℝ v (Boundary.radial K (t • x)) := by
    rwa [radial_smul K x ht,radial_fixed hi hx]
  rw [Gibbs.weakPull,hp.eq_of_nhds,hp.fderiv_eq,
    fderiv_comp _ hd (ray_derivative hi hs he hx ht).1,Function.comp_apply,
    radial_smul K x ht,radial_fixed hi hx,← hv,map_apply_ιMulti]
  exact pull_eval a η hu _

end
end Dar.Boundary.Smoothing
