module

public import Dar.BoundaryCost
public import Dar.BoundaryLimit
public import Dar.BoundaryTransport

@[expose] public section

/-!
# An integrated bound for the motion of both supporting planes

A test gives a bound for every normal, including normals outside
the contact set. By taking the smaller of the two bounds we may
integrate separately against the two lifts. Balance removes both
translation terms even if a translation varies with time.
-/

open MeasureTheory Set Metric ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary
open Competitor Cut Perturbed

variable {n : ℕ} {K L C : ConvexBody (E n)} {F G : U n × E n → ℝ}
    {μ ν : Measure (U n)}

variable [NeZero n] {ρ ξ : Measure (U n × E n)}

noncomputable def envelope (K C : ConvexBody (E n)) (F : U n × E n → ℝ)
    (a b : E n) (t r : ℝ) (z : U n × E n) : ℝ :=
  h K z.1 - h C z.1 - ⟪b,z.1.val⟫ - t * (F (z.1,z.2+a) - r)

omit [NeZero n] in
theorem envelope_continuous (K C : ConvexBody (E n)) (hF : Test F) (a b : E n) (t r : ℝ) :
    Continuous (envelope K C F a b t r) := by
  have hk : Continuous (h K) := Convex.continuous_innerSupportFun_sphere K
  have hc : Continuous (h C) := Convex.continuous_innerSupportFun_sphere C
  have hf := hF.cont
  unfold envelope
  fun_prop

omit [NeZero n] in
theorem test_radius (K : ConvexBody (E n)) (hF : Test F) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {x y a b : E n}, x+a ∈ K → y+b ∈ K →
      dist y x < δ → dist b a < δ → ∀ u : U n, F (u,x+a) - r ≤ F (u,y+b) := by
  have hu := (isCompact_univ.prod K.isCompact).uniformContinuousOn_of_continuous
    hF.cont.continuousOn
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu r hr
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro x y a b hx hy hxy hab u
  have h : dist (u,y+b) (u,x+a) < δ := by
    rw [Prod.dist_eq,dist_self]
    exact max_lt hδ ((dist_add_add_le y b x a).trans_lt (by linarith))
  have hv := hd (u,y+b) ⟨mem_univ _,hy⟩ (u,x+a) ⟨mem_univ _,hx⟩ h
  rw [Real.dist_eq] at hv
  linarith [(abs_lt.mp hv).1]

theorem envelope_integral (hn : 2 ≤ n) (hc : Contacts K L C μ ν) (hF : Test F)
    (hle : ρ ≤ joint C) (hρ : ρ.map Prod.fst = μ)
    (a b : E n) (t r : ℝ) :
    (∫ z, envelope K C F a b t r z ∂ρ) =
      -t * ((∫ z, F (z.1,z.2+a) ∂ρ) - ρ.real univ * r) := by
  have hC : (interior (C : Set (E n))).Nonempty := ⟨0,hc.inside⟩
  have := joint_finite hn hC
  have := isFiniteMeasure_of_le _ hle
  have := hc.finite
  have hi : Integrable (fun u : U n => (u : E n)) μ :=
    continuous_subtype_val.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hh : (∫ z : U n × E n, ⟪b,z.1.val⟫ ∂ρ) = 0 := by
    have h0 : (∫ u : U n, ⟪b,u.val⟫ ∂μ) = 0 := by
      rw [integral_inner hi,hc.symm.balance,inner_zero_right]
    rw [← hρ,integral_map measurable_fst.aemeasurable
      (show Continuous (fun u : U n => ⟪b,u.val⟫) by fun_prop).aestronglyMeasurable] at h0
    exact h0
  have hl := hc.left
  rw [← hρ] at hl
  have he : envelope K C F a b t r =ᵐ[ρ]
      fun z => -⟪b,z.1.val⟫ - t * (F (z.1,z.2+a) - r) := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hl] with z hz
    simp only [envelope,hz,sub_self,zero_sub]
  have hf : Integrable (fun z : U n × E n => F (z.1,z.2+a)) ρ := by
    apply integrable_joint hn hC hle
    have := hF.cont
    fun_prop
  have hb : Integrable (fun z : U n × E n => ⟪b,z.1.val⟫) ρ :=
    integrable_joint hn hC hle (by fun_prop)
  have hi₁ : Integrable (fun z : U n × E n => -⟪b,z.1.val⟫) ρ := hb.neg
  have hi₂ : Integrable (fun z : U n × E n => t * (F (z.1,z.2+a) - r)) ρ :=
    (hf.sub (integrable_const r)).const_mul t
  rw [integral_congr_ae he,integral_sub hi₁ hi₂,integral_neg,hh,integral_const_mul,
    integral_sub hf (integrable_const _),integral_const,smul_eq_mul]
  ring

end Dar.Boundary
