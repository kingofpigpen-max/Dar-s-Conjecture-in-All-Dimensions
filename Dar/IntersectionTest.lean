module

public import Dar.IntersectionDomain
public import Dar.PullbackApproximation

@[expose] public section

/-!
# The upper estimate on a parallel body

Fix a representative on the original level. Extend its field from
the closed higher level and choose one constant for all radii. The
energy on every compact part of the higher level is bounded by the
integral of the same majorant on the corresponding parallel body.
-/

open MeasureTheory Set ConvexBody Filter Topology Metric
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary.Intersection
open Competitor

variable {n : ℕ} {K L C Y : ConvexBody (E n)} {t r β : ℝ} {x y z o : E n} {u v : U n}

open Module Vanishing TauCeti
open scoped Manifold

variable [NeZero n] {k : ℕ} {a M : ℝ} {ω : U n → Blade n k}

theorem transfer_test (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (ht : 0 < t) (he : L = Y+t • unitBall n) (ho : o ∈ interior (C : Set (E n)))
    (hβ : 1 ≤ β) (ha : β < a) (hr : 0 < r)
    (hM : ∀ u v : U n, gap K C o β u * ((2/t)*gap K C o β v)^k * ‖ω v‖^2 ≤ M)
    (hz : (u,z) ∈ bundle (C+r • unitBall n)) (hu : u ∈ domain K C o a)
    (hd : DifferentiableAt ℝ (transfer C Y t) z) (hg : DifferentiableAt ℝ (gauss C) z)
    (hp : u ∈ sectorL K L C → transfer C Y t =ᶠ[𝓝 z] gauss C) (ξ : Blade n k) :
    (gap K C o β u)^(k+1) *
      ⟪ω (imageNormal C L z),exteriorPower.map k (fderiv ℝ (transfer C Y t) z).toLinearMap ξ⟫^2 ≤
      majorant K L C (band K C o a) (gap K C o β) ω M (u,z) * ⟪curvature C k z ξ,ξ⟫ := by
  have h₀ : 0 < coreDist C z := by rwa [coreDist_eq hr.le hz]
  have hq : 0 < gap K C o β u := domain_le ho ha hu
  have hs := gap_strict ho hβ hq
  rw [majorant,Pi.add_apply]
  by_cases h : u ∈ sectorL K L C
  · have hh : (u,z) ∈ Prod.fst ⁻¹' (sectorL K L C ∩ band K C o a) := ⟨h,domain_band hu⟩
    have hh' : (u,z) ∉ Prod.fst ⁻¹' edge K L C := fun p => p.2 h
    rw [indicator_of_mem hh,indicator_of_notMem hh',add_zero,
      image_sector hi ht he ⟨o,ho⟩ hr hz h]
    exact sharp_bound hq le_rfl h₀ hg (hp h) _ _
  · have hh : (u,z) ∉ Prod.fst ⁻¹' (sectorL K L C ∩ band K C o a) := fun p => h p.1
    have hh' : (u,z) ∈ Prod.fst ⁻¹' edge K L C := ⟨hs,h⟩
    rw [indicator_of_notMem hh,indicator_of_mem hh',zero_add]
    obtain ⟨ez,hx⟩ := parallel_point hr.le hz
    obtain ⟨y,b,m⟩ := exists_match hi ht he ho hβ hx hq
    have hl : 0 ≤ ⟪curvature C k z ξ,ξ⟫ := (curvature_positive h₀ hg k).2 _
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hM u (imageNormal C L z)) hl)
    have H := m.pullback hi ht he ho hβ hr (ez ▸ hd) (ez ▸ hg) hq le_rfl
      (ω (imageNormal C L z)) ξ
    rw [← ez] at H
    exact H

variable [Fact (finrank ℝ (E n) = n-1+1)]

theorem parallel_upper (hn : 2 ≤ n) (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (ht : 0 < t) (he : L = Y+t • unitBall n) (ho : o ∈ interior (C : Set (E n)))
    (hβ : 1 ≤ β) (ha : β < a) (hr : 0 < r)
    (hP : Smoothing.PullbackApproximation (C+r • unitBall n) C)
    (hk : 1 ≤ k) (hk' : k ≤ n-3)
    (η : closedForms (𝓡 (n-1)) (domain K C o β) k)
    (hw : Continuous ω) (hew : EqOn ω (normalVector η) (band K C o a))
    (hm : 0 ≤ M) (hM : ∀ u v : U n, gap K C o β u * ((2/t)*gap K C o β v)^k * ‖ω v‖^2 ≤ M)
    {T : Set (U n)} (hT : IsCompact T) (hTD : T ⊆ domain K C o a) :
    Smoothing.minimum (C+r • unitBall n) C (gap K C o β) T hk
        (periods (𝓡 (n-1)) (domain K C o β) hk η) ≤
      ENNReal.ofReal (∫ z, majorant K L C (band K C o a) (gap K C o β) ω M z
        ∂joint (C+r • unitBall n)) := by
  have hC : (interior (C : Set (E n))).Nonempty := ⟨o,ho⟩
  have hcr := hC.mono (interior_mono (parallel_subset C r))
  have hI := majorant_integrable hn hC hr (compact_band K C o a).measurableSet
    (continuous_gap K C o β) hw K L M
  have hN := majorant_nonneg hn hC hr
    (fun u hu => (show 0 < gap K C o β u from band_subset ho ha hu).le) hm K L ω
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (setIntegral_le_integral
    (s:=Prod.fst ⁻¹' T) hI hN))
  refine hP (domain_le ho ha) hk hk' hT hTD (continuous_gap K C o β)
    (fun _ hu => domain_le ho ha hu) η (transfer C Y t) (imageNormal C L) (transfer_lip _ _ _)
    ?_ _ (fun _ _ _ => hI.integrableOn) ?_
  · rintro ⟨u,z⟩ hz hu
    obtain ⟨_,eq,h⟩ := image_domain hi ht he ho (hβ.trans ha.le) hr (u:=u) (z:=z) hz hu
    refine ⟨eq,fun p q h₁ h₂ h₃ => ?_⟩
    obtain ⟨v,hv,hv'⟩ := h p q h₁ h₂ h₃
    exact ⟨v,domain_le ho ha hv,hv'⟩
  · filter_upwards [hN,transfer_ae_joint hn hr hcr Y t,joint_bundle hn hcr,
      gauss_ae_joint hn hr hcr,transfer_ae_sector hn hi hC ht he hr] with z h₁ h₂ hz hg hp hu
    refine ⟨h₁,h₂,fun ξ => ?_⟩
    have hv := (image_domain hi ht he ho (hβ.trans ha.le) hr (u:=z.1) (z:=z.2) hz hu).1
    rw [← hew (domain_band hv)]
    exact transfer_test hi ht he ho hβ ha hr hM hz hu h₂ hg hp ξ

end Dar.Boundary.Intersection
