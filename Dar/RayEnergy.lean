module

public import Dar.RayMetric
public import Dar.GibbsPointwise

@[expose] public section

/-!
# Transfer of a boundary energy to the gauge metric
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

include hi hs he hx ht in
theorem ray_curvature (hd : DifferentiableAt ℝ (gauss Y) x) (w : Fin k → E n) :
    let ξ := ιMulti ℝ k (fderiv ℝ (Boundary.radial K) (t • x) ∘ w)
    ⟪curvature Y k x ξ,ξ⟫ ≤ (⟪(normal K x).val,x⟫ / t^2)^k *
      ‖ιMulti ℝ k (Gibbs.root (fderiv ℝ (gradient (potential K)) (t • x)) ∘ w)‖^2 := by
  have hb : (normal K x,x) ∈ bundle (Y+s • unitBall n) := by
    rw [← he]
    exact mem_bundle_iff.mpr (normal_spec ⟨0,hi⟩ hx)
  have h₀ : 0 < coreDist Y x := by rw [coreDist_eq hs.le hb]; exact hs
  exact projected_metric (shape_positive h₀ hd)
    (Gibbs.positive_hessian (potential_convex hi) (potential_diff hi hs he) _)
    (div_nonneg (normal_inner_pos hi hx).le (sq_nonneg _))
    (radial_metric hi hs he hx ht hd) w

variable [Fact (finrank ℝ (E n) = n-1+1)] {A : Opens (U n)}

variable (hp : Γ =ᶠ[𝓝 (t • x)] v ∘ Boundary.radial K)
  (hdv : DifferentiableAt ℝ v x)

include hi hs he hx ht hp hdv in
theorem ray_energy (hd : DifferentiableAt ℝ (gauss Y) x)
    (a : A) (η : closedForms (𝓡 (n-1)) A k)
    {u : U n} (hu : u ∈ A) (hv : u.val = v x)
    {f g : ℝ} (hf : 0 < f) (hg : 0 ≤ g)
    (hg₁ : ∀ ξ : Blade n k, f^(k+1) *
      ⟪normalVector η u, exteriorPower.map k (fderiv ℝ v x).toLinearMap ξ⟫^2 ≤
        g * ⟪curvature Y k x ξ,ξ⟫)
    {G : E n → ℝ} (hG : g / f^(k+1) * (⟪(normal K x).val,x⟫ / t^2)^k ≤ G (t • x)) :
    Gibbs.EnergyAt (potential K) (Gibbs.weakPull Γ (pull a η)) G (t • x) := by
  intro w
  let ξ := ιMulti ℝ k (fderiv ℝ (Boundary.radial K) (t • x) ∘ w)
  have h := hg₁ ξ
  rw [ray_pull hi hs he hx ht hp hdv a η hu hv]
  rw [mul_comm] at h
  refine ((le_div_iff₀ (pow_pos hf _)).mpr h).trans ?_
  rw [← div_mul_eq_mul_div]
  refine (mul_le_mul_of_nonneg_left (ray_curvature hi hs he hx ht hd w)
    (div_nonneg hg (pow_pos hf _).le)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hG (sq_nonneg _)

end
end Dar.Boundary.Smoothing
