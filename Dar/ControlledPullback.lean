module

public import Dar.ControlledMajorant
public import Dar.ControlledForm

@[expose] public section

/-!
# The data for approximation of a transferred representative

The Lipschitz map is differentiated only on the surface set where
the original inequality holds. Radial projection takes almost every
point of the annulus into that set.
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Metric exteriorPower
open scoped ContDiff RealInnerProductSpace Pointwise NNReal Manifold Topology

namespace Dar.Boundary.Smoothing
open Competitor Vanishing Gibbs

noncomputable section

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {x : E n}
  {r s t : ℝ} {Γ v : E n → E n} {M : ℝ≥0}
variable {J : Set (U n)} {A D : Opens (U n)} {W : Set (E n)}

namespace Neighborhood

variable (N : Neighborhood K v A D J)

variable [Fact (finrank ℝ (E n) = n-1+1)]

theorem controlled (hn : 2 ≤ n) (hi : (0:E n) ∈ interior (K : Set (E n))) (hs : 0 < s)
    (he : K = Y+s • unitBall n) {f : U n → ℝ}
    (hf : Continuous f) (hp : ∀ u ∈ D, 0 < f u)
    (a : A) (η : closedForms (𝓡 (n-1)) A k) (V : E n → U n)
    (hv : ∀ z ∈ bundle K, z.1 ∈ D → (V z.2).val = v z.2 ∧ V z.2 ∈ A)
    (g : U n × E n → ℝ)
    (hg : ∀ J : Set (U n), IsCompact J → J ⊆ D → IntegrableOn g (Prod.fst ⁻¹' J) (joint K))
    (hg₁ : ∀ᵐ z ∂joint K, z.1 ∈ D → 0 ≤ g z ∧ DifferentiableAt ℝ v z.2 ∧
      ∀ ξ : Blade n k, (f z.1)^(k+1) *
        ⟪normalVector η (V z.2),exteriorPower.map k (fderiv ℝ v z.2).toLinearMap ξ⟫^2 ≤
          g z * ⟪curvature Y k z.2 ξ,ξ⟫) :
    ∃ α : E n → Gibbs.Form n k, ∃ g' : E n → ℝ, Controlled (potential K) α g' ∧
      EqOn α (weakPull N.Γ (pull a η)) N.W := by
  obtain ⟨α,hm,hb,hα,h₀⟩ := weak_model N.compact_W N.lip.choose_spec N.image a η
  obtain ⟨G,hG,hG₀,hI,hM⟩ := N.majorant hn hi hs he hf hp (hg N.B N.compact_B N.sub_B) k
  obtain ⟨b,hb',hband⟩ := N.enclosing_band hi
  have hfg := ae_of_ae_map (ae_pair hn (show (interior (K : Set (E n))).Nonempty from ⟨0,hi⟩)) hg₁
  refine ⟨α,G,⟨hm,hb,hG,hG₀,hI,?_⟩,hα⟩
  filter_upwards [hM,radial_ae_diff hi hs he hn N.r_pos hb',
    ray_exception hn hi hs he N.r_pos hb' hfg] with y hmy hdy hfy
  by_cases hy : y ∈ N.W
  · let x := Boundary.radial K y
    let t := gauge (K : Set (E n)) y
    have hr : N.r < t := N.away y hy
    have ht := N.r_pos.trans hr
    have hy₀ : y ≠ 0 := by
      intro h
      simp [t,h] at ht
    have hx : x ∈ frontier (K : Set (E n)) := radial_mem_frontier hi hy₀
    have hu : normal K x ∈ D := N.sub_B (N.normal_mem hi hs he hy)
    obtain ⟨hv₁,hv₂⟩ := hv (normal K x,x) (mem_bundle_iff.mpr (normal_spec ⟨0,hi⟩ hx)) hu
    obtain ⟨h₁,h₂,h₃⟩ := hfy (hband hy) hu
    have htx : t • x = y := gauge_radial hi hy₀
    have hd := ray_energy hi hs he hx ht (ray_local hi hx ht N.lift hr) h₂ (hdy (hband hy))
      a η hv₂ hv₁ (hp _ hu) h₁ h₃ (G:=G) (by rw [htx]; exact hmy hy)
    rw [htx] at hd
    intro w
    rw [hα hy]
    exact hd w
  · intro w
    rw [h₀ hy]
    change (0:ℝ)^2 ≤ _
    rw [sq,zero_mul]
    exact mul_nonneg (hG₀ _) (sq_nonneg _)

end Neighborhood

end
end Dar.Boundary.Smoothing
