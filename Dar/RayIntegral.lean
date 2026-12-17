module

public import Dar.RayAction

@[expose] public section

/-!
# Uniform integral control of the radial form

The constant depends only on the radii, the dimension and the degree.
It remains bounded when smooth bodies approach a parallel body.
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Metric exteriorPower
open scoped RealInnerProductSpace Pointwise NNReal Manifold Topology

namespace Dar.Boundary.Smoothing
open Competitor Vanishing

noncomputable section

variable {n k : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {x : E n}
  {r s t : ℝ} {Γ v : E n → E n} {M : ℝ≥0}

variable [Fact (finrank ℝ (E n) = n-1+1)] {A : Opens (U n)}

theorem ray_integral (n k : ℕ) [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]
    (hn : 2 ≤ n) (_hk : 1 ≤ k) (_hk' : k ≤ n-3) {r R a b : ℝ}
    (hr : 0 < r) (hR : 0 < R) (ha : 0 < a) (hb : a < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K Y : ConvexBody (E n)} {s : ℝ}, r ≤ s →
      K = Y+s • unitBall n → ball (0:E n) r ⊆ (K : Set (E n)) →
      (K : Set (E n)) ⊆ closedBall 0 R → K.IsC2Plus → Forms.Projective.Pole.SmoothAway K.innerSupportFun →
      ∀ {A : Opens (U n)} {D : Set (U n)}, IsCompact D → D ⊆ A →
      ∀ (a₀ : A) (η : closedForms (𝓡 (n-1)) A k),
        ∃ g : E n → ℝ, Measurable g ∧ (∀ y, 0 ≤ g y) ∧ Integrable g ∧
          (∫ y, g y) ≤ C * action K Y (fun _ => 1) D (normalVector η) ∧
          (∀ᵐ y ∂volume, y ∈ rayDomain K a b D →
            Gibbs.EnergyAt (potential K) (rayForm K a₀ η) g y) := by
  let l := a/R
  let d := b/r+a/R
  let c := (R/l^2)^k
  have hl : 0 < l := div_pos ha hR
  have hd : l < d := lt_add_of_pos_left _ (div_pos (ha.trans hb) hr)
  have hd' := hl.trans hd
  have hp : 0 < c := pow_pos (by positivity) _
  refine ⟨c*((d-l)*(R*d^(n-1))),by have := sub_pos.mpr hd; positivity,?_⟩
  intro K Y s hrs he h₁ h₂ _ _ A D hD hDA a₀ η
  have hs := hr.trans_le hrs
  have hi : (0:E n) ∈ interior (K : Set (E n)) :=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds _ hr) h₁)
  obtain ⟨ω,hω,hew⟩ := extend_blade hD A.isOpen hDA (normalVector_continuous η)
  obtain ⟨g,hg,hg₀,hg₁,hg₂,hg₃⟩ := boundary_density hn hi hs he hD hω a₀.val
  obtain ⟨hI,hbnd⟩ := band_integral hn hi hs he hl hd.le h₂ hg hg₀ hg₁
  let G := fun y => c * onBand K l d g y
  refine ⟨G,measurable_const.mul (onBand_measurable hi l d hg),fun y =>
    mul_nonneg hp.le (indicator_nonneg (fun _ _ => hg₀ _) y),hI.const_mul c,?_,?_⟩
  · rw [action_congr K Y _ hD.measurableSet hew.symm,← hg₂,mul_assoc c]
    unfold G
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hbnd hp.le
  filter_upwards [radial_ae_diff hi hs he hn hl hd.le] with y hy
  rintro ⟨hy₁,hy₂,hu⟩
  have hn₀ := norm_pos_iff.mp (ha.trans_le hy₁)
  have hband : y ∈ gaugeBand K l d := norm_band hi hr hR h₁ h₂ ha hy₁ hy₂
  let x := Boundary.radial K y
  let t := gauge (K : Set (E n)) y
  have ht : 0 < t := radial_gauge_pos hi hn₀
  have htx : t • x = y := gauge_radial hi hn₀
  have hx : x ∈ frontier (K : Set (E n)) := radial_mem_frontier hi hn₀
  have hu' : normal K x ∈ D := by
    obtain ⟨u,hU,hu⟩ := hu
    rw [rayGauss_eq hi hs he hn₀] at hu
    exact (show u = normal K x from Subtype.ext hu) ▸ hU
  have hq := hg₃ x hx hu'
  rw [hew hu'] at hq
  have hupp := (height_le_norm K x).trans
    (mem_closedBall_zero_iff.mp (h₂ (K.isClosed.frontier_subset hx)))
  have hscale : (⟪(normal K x).val,x⟫/t^2)^k ≤ c :=
    pow_le_pow_left₀ (div_nonneg (normal_inner_pos hi hx).le (by positivity))
      (div_le_div₀ hR.le hupp (by positivity)
        (pow_le_pow_left₀ hl.le (show l ≤ t from hband.1) _)) _
  have hG : g x * (⟪(normal K x).val,x⟫/t^2)^k ≤ G (t • x) := by
    unfold G
    rw [htx,onBand,indicator_of_mem hband,Function.comp_apply,mul_comm]
    exact mul_le_mul_of_nonneg_right hscale (hg₀ x)
  exact htx ▸ ray_form_energy hi hs he hx ht (hy hband) a₀ η (hDA hu') (hg₀ x) hq hG

end
end Dar.Boundary.Smoothing
