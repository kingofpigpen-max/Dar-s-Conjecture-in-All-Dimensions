module

public import Dar.RayIntegral
public import Dar.GibbsAmbient

@[expose] public section

/-!
# Uniform first moments on a radial band

A Lipschitz bound on the gradient bounds the exterior power of the
positive square root of the Hessian. Evaluation on simple vectors
then bounds the operator norm, with a constant independent of the body.
-/

open Set ConvexBody TopologicalSpace Module MeasureTheory TauCeti Filter Metric exteriorPower
open scoped RealInnerProductSpace Pointwise NNReal Manifold Topology

namespace Dar.Boundary.Smoothing
open Competitor Vanishing

noncomputable section

private def wedgeNorm (n k : ℕ) :=
  ‖AlternatingMap.toContinuousAlternatingMap (ιMulti ℝ k (M := E n))‖

private theorem norm_of_energy {n k : ℕ} {F : E n → ℝ} {x : E n}
    {α : E n → E n [⋀^Fin k]→L[ℝ] ℝ} {g : E n → ℝ} {L : ℝ≥0}
    (hl : LipschitzWith L (gradient F))
    (hp : (fderiv ℝ (gradient F) x).IsPositive)
    (hg : 0 ≤ g x) (he : Gibbs.EnergyAt F α g x) :
    ‖α x‖ ≤ (Real.sqrt ((L:ℝ)^k) * wedgeNorm n k) * (1 + g x) := by
  have hw : 0 ≤ wedgeNorm n k := by unfold wedgeNorm; positivity
  apply ContinuousAlternatingMap.opNorm_le_bound _ (by positivity)
  intro w
  have hj : ‖ιMulti ℝ k w‖ ≤ wedgeNorm n k * ∏ i, ‖w i‖ := by
    simpa only [AlternatingMap.coe_toContinuousAlternatingMap,wedgeNorm] using
      (AlternatingMap.toContinuousAlternatingMap (ιMulti ℝ k (M := E n))).le_opNorm w
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.norm_eq_abs,sq_abs]
  refine (he w).trans ((mul_le_mul_of_nonneg_left (Gibbs.root_blade_bound hp
    (norm_fderiv_le_of_lipschitz ℝ hl) w) hg).trans ?_)
  calc
    _ ≤ (1 + g x)^2 * ((L:ℝ)^k * (wedgeNorm n k * ∏ i, ‖w i‖)^2) :=
      mul_le_mul (by nlinarith [sq_nonneg (g x)]) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hj _) (by positivity)) (by positivity) (by positivity)
    _ = _ := by
      simp only [mul_pow,Real.sq_sqrt (pow_nonneg L.coe_nonneg k)]
      ring

theorem ray_l1 (n k : ℕ) [NeZero n] [Fact (finrank ℝ (E n) = n-1+1)]
    (_hn : 2 ≤ n) (_hk : 1 ≤ k) (_hk' : k ≤ n-3) {r R a b : ℝ}
    (hr : 0 < r) (hR : 0 < R) (_ha : 0 < a) (_hb : a < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K Y : ConvexBody (E n)} {s : ℝ}, r ≤ s →
      K = Y+s • unitBall n → ball (0:E n) r ⊆ (K : Set (E n)) →
      (K : Set (E n)) ⊆ closedBall 0 R → K.IsC2Plus → Forms.Projective.Pole.SmoothAway K.innerSupportFun →
      ∀ {A : Opens (U n)} {D : Set (U n)}, IsCompact D → D ⊆ A →
      ∀ (a₀ : A) (η : closedForms (𝓡 (n-1)) A k) (g : E n → ℝ),
        Measurable g → (∀ y, 0 ≤ g y) → Integrable g →
        (∀ᵐ y ∂volume, y ∈ rayDomain K a b D →
          Gibbs.EnergyAt (potential K) (rayForm K a₀ η) g y) →
        (∫ x in rayDomain K a b D, ‖rayForm K a₀ η x‖) ≤ C * (1 + ∫ y, g y) := by
  obtain ⟨L,hL⟩ := potential_lipschitz_ball n hr hR hr
  let M := Real.sqrt ((L:ℝ)^k) * wedgeNorm n k
  let V := volume.real (closedBall (0:E n) b)
  have hV : 0 ≤ V := measureReal_nonneg
  have hM : 0 ≤ M := by unfold M wedgeNorm; positivity
  refine ⟨(M+1)*(1+V),by positivity,?_⟩
  intro K Y s hrs he h₁ h₂ _ _ A D hD _ a₀ η g _ hg hi ha
  have h0 : (0:E n) ∈ interior (K : Set (E n)) :=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds _ hr) h₁)
  have eq : K = (Y+(s-r) • unitBall n)+r • unitBall n := by
    rw [he,add_assoc]
    congr 1
    apply SetLike.coe_injective
    rw [coe_add,coe_smul,coe_smul,coe_smul,← (unitBall n).convex.add_smul
      (sub_nonneg.mpr hrs) hr.le,sub_add_cancel]
  have hl := hL K _ h₁ h₂ eq
  have hm : Measurable (rayGauss K) :=
    hl.continuous.measurable.norm.inv.smul hl.continuous.measurable
  let S := rayDomain K a b D
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_norm).inter
      ((measurableSet_le measurable_norm measurable_const).inter
        (hm (hD.image continuous_subtype_val).measurableSet))
  have hsub : S ⊆ closedBall (0:E n) b := fun _ hy => mem_closedBall_zero_iff.mpr hy.2.1
  have hfin : volume S ≠ ⊤ :=
    ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne
  have ho : IntegrableOn (fun _ : E n => (1:ℝ)) S := integrableOn_const hfin
  have hi' : IntegrableOn g S := hi.integrableOn
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    ((ho.add hi').const_mul M) ?_).trans ?_
  · filter_upwards [ae_restrict_mem hS,ae_restrict_of_ae ha] with y hy hy'
    exact norm_of_energy hl (Gibbs.positive_hessian (potential_convex h0)
      (potential_diff h0 hr eq) y) (hg y) (hy' hy)
  · rw [integral_const_mul,integral_add' ho hi',setIntegral_const,smul_eq_mul,mul_one]
    have hv : volume.real S ≤ V := measureReal_mono hsub measure_closedBall_lt_top.ne
    have hle := integral_mono_measure (Measure.restrict_le_self (s := S))
      (ae_of_all _ hg) hi
    have hp : 0 ≤ ∫ y, g y := integral_nonneg hg
    calc
      _ ≤ M * (V + ∫ y, g y) := mul_le_mul_of_nonneg_left (add_le_add hv hle) hM
      _ ≤ _ := by
        rw [mul_assoc (M+1)]
        exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
          (by nlinarith only [mul_nonneg hV hp]) (by positivity) (by positivity)

end
end Dar.Boundary.Smoothing
