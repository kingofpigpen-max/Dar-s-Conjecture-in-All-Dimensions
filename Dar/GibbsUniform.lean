module

public import Dar.GibbsCharge
public import Dar.GibbsNear

@[expose] public section

/-!
# Bounds uniform in the potential

Only a quadratic lower bound, a local bound on the gradient and the
normalization at zero enter the estimate for the Jacobian. Uniform
Lipschitz control of the gradients gives a common choice of scale for
the homotopy.
-/

open Module Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace NNReal ENNReal

namespace Dar.Gibbs
open Competitor
variable {n : ℕ} [NeZero n] {F : E n → ℝ} {c h : ℝ}

theorem Potential.uniform_radius (H : Potential F) (hc : 0 < c)
    (hl : ∀ x, c*‖x‖^2 ≤ F x) (hf : F 0 = 0) (hh : h ∈ Ioc (0:ℝ) 1)
    {u : E n} {D : ℝ} (hu : ‖u‖ ≤ D) {x : E n} (hx : x ∈ zone F h u) :
    ‖x‖ ≤ max 1 ((height n+D)/c) := by
  obtain ⟨y,hy⟩ := exists_minimizer H.diff.continuous hc hl u
  have he := (H.zone_patch hh.1 hy hx).depth
  have hz := hy 0
  rw [hf,inner_zero_right] at hz
  have hu' := (real_inner_le_norm u x).trans
    (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  have hb := (div_le_iff₀ hh.1).mp he
  by_cases h₁ : ‖x‖ ≤ 1
  · exact h₁.trans (le_max_left _ _)
  have ht := lt_of_not_ge h₁
  refine le_trans ?_ (le_max_right _ _)
  apply (le_div_iff₀ hc).mpr
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans ht)
  nlinarith only [hb,hu',hz,hl x,mul_le_mul_of_nonneg_left (hh.2.trans ht.le) (height_pos n).le]

theorem uniform_charge (n : ℕ) [NeZero n] {c : ℝ} (hc : 0<c) (R D : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∀ {F:E n→ℝ}, Potential F → (∀ x,c*‖x‖^2 ≤ F x) → F 0 = 0 →
      (∀ y ∈ closedBall (0:E n) R, ‖gradient F y‖ ≤ D) →
      ∀ J : Set (E n), MeasurableSet J → J ⊆ closedBall (0:E n) R →
      ∀ h ∈ Ioc (0:ℝ) 1, IntegrableOn (charge F h) J ∧ ∫ y in J, charge F h y ≤ C := by
  let M := R + max 1 ((height n+D)/c)
  let B := closedBall (0:E n) M
  have hb : volume B ≠ ∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  refine ⟨volume.real B + 1,add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one,?_⟩
  intro F H hl hf hg J hj hsub h hh
  let S := J ∩ {x | DifferentiableAt ℝ (gradient F) x}
  have hS : MeasurableSet S := hj.inter (measurableSet_of_differentiableAt ℝ _)
  have he : J =ᵐ[volume] S := by
    filter_upwards [H.lip.choose_spec.ae_differentiableAt (μ:=volume)] with x hx
    exact ⟨fun h => ⟨h,hx⟩,fun h => h.1⟩
  have hd : ∀ x ∈ S, HasFDerivWithinAt (centerMap F h) (centerJac F h x) S x :=
    fun x hx => (H.centerMap_deriv hh.1 hx.2).hasFDerivWithinAt
  have hin : InjOn (centerMap F h) S := (H.centerMap_injective hh.1).injOn
  have hs : centerMap F h '' S ⊆ B := by
    rintro _ ⟨x,hx,rfl⟩
    have hx' := hsub hx.1
    apply mem_closedBall_zero_iff.mpr
    refine (norm_add_le _ _).trans (add_le_add (mem_closedBall_zero_iff.mp hx')
      (H.uniform_radius hc hl hf hh (hg x hx') ?_))
    simpa only [T,map_zero,add_zero] using
      H.T_in_zone hh.1 (gradient F x) ((norm_zero (E:=E n)).le.trans (smallRadius_pos n).le)
  have hjac : (fun x => |(centerJac F h x).det| • (1:ℝ)) = charge F h := by
    funext x
    rw [H.centerJac_det hh.1,smul_eq_mul,mul_one]
    exact abs_of_nonneg (H.charge_nonneg hh.1 x)
  obtain ⟨C,-,hC⟩ := H.charge_bound R
  refine ⟨(hC J hj hsub h hh).1,?_⟩
  have heq := integral_image_eq_integral_abs_det_fderiv_smul volume hS hd hin (fun _ => (1:ℝ))
  rw [hjac] at heq
  rw [Measure.restrict_congr_set he,← heq,setIntegral_const,smul_eq_mul,mul_one]
  exact (measureReal_mono hs hb).trans (le_add_of_nonneg_right zero_le_one)

theorem uniform_near (n : ℕ) [NeZero n] (L : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h ∈ Ioc 0 h₀, ∀ {F:E n→ℝ}, Potential F →
      LipschitzWith L (gradient F) → ∀ z ∈ noiseBall n,
      (∀ u, dist (gradient F (T F h z u)) u < ε) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ y, dist (gradient F (mix F h s y z)) (gradient F y) < ε := by
  let d := (1/2:ℝ) / (L+1:ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hL : (L:ℝ) * d ≤ 1/2 := by
    unfold d
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have hc := height_pos n
  refine ⟨(d/2*ε^2/2) / height n,by positivity,?_⟩
  intro h hh F H hl z hz
  have hs (u y x : E n) (hu : ∀ z, F y-⟪u,y⟫ ≤ F z-⟪u,z⟫)
      (hx : excess F h u y x ≤ height n) : dist (gradient F x) u < ε := by
    have ha := H.gap_controls_gradient hl hd hL hu x
    have hb := (div_le_iff₀ hh.1).mp hx
    have he := (le_div_iff₀ hc).mp hh.2
    rw [dist_eq_norm]
    by_contra! hn
    have hh' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hn 2) (by positivity : 0 ≤ d/2)
    linarith only [ha,hb,he,hh',show 0 < d/2*ε^2 by positivity]
  have ht := fun u => H.T_in_zone hh.1 u (mem_closedBall_zero_iff.mp hz)
  constructor
  · intro u
    obtain ⟨_,hp,hg⟩ := H.growth
    obtain ⟨y,hy⟩ := exists_minimizer H.diff.continuous hp hg u
    exact hs u y _ hy (H.zone_patch hh.1 hy (ht u)).depth
  intro s hseg y
  rcases hseg.1.eq_or_lt with he|he
  · simpa [← he,mix] using hε
  apply hs _ y _ (H.minimizes y)
  have ho := H.segment_excess hh.1 (H.minimizes y) (ht _) he hseg.2 0
    (by rw [norm_zero]; have := innerSize_pos n; positivity)
  rw [map_zero,add_zero] at ho
  exact ho.trans (mul_le_of_le_one_left (height_pos n).le hseg.2)

end Dar.Gibbs
