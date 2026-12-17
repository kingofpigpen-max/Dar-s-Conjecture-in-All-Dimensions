module

public import Dar.GibbsShellBound
public import Dar.GibbsSliceEnergy
public import Dar.GibbsSliceJensen
public import Dar.CurvatureIntegrable

@[expose] public section

/-!
# Uniform curvature energy of the averaged representative
-/

open Set Metric MeasureTheory Filter Module TauCeti exteriorPower ConvexBody
open scoped RealInnerProductSpace Pointwise NNReal ContDiff

namespace Dar.Gibbs
open Competitor Boundary

noncomputable section

variable {n k : ℕ}

variable [NeZero n] {K Y : ConvexBody (E n)} {s h r R : ℝ}
  {α : E n → Form n k} {g : E n → ℝ}

omit [NeZero n] in
private theorem average_measurable_energy (Y : ConvexBody (E n))
    {v : U n → Blade n k} (hm : Measurable v) :
    Measurable (fun z : U n × E n => ⟪curvature Y k z.2 (v z.1),v z.1⟫) := by
  have hc : Continuous (fun p : CurvatureOp n k × Blade n k => ⟪p.1 p.2,p.2⟫) :=
    (continuous_fst.clm_apply continuous_snd).inner continuous_snd
  exact hc.measurable.comp (((measurable_curvature Y k).comp measurable_snd).prodMk
    (hm.comp measurable_fst))

private theorem ae_positive (hn : 2 ≤ n) (hi : (0:E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n) (k : ℕ) :
    ∀ᵐ x ∂surf K, DifferentiableAt ℝ (gauss Y) x ∧ (curvature Y k x).IsPositive := by
  subst K
  filter_upwards [gauss_ae_surf hn hs ⟨0,hi⟩,ae_frontier _] with x hd hx
  have hb := mem_bundle_iff.mpr (normal_spec ⟨0,hi⟩ hx)
  have hx' : 0 < coreDist Y x := by rw [coreDist_eq hs.le hb]; exact hs
  exact ⟨hd,curvature_positive hx' hd k⟩

private theorem bound_by_allowance (hn : 2 ≤ n) (hi : (0:E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n)
    (hr : 0 < r) (hR : 0 < R) (hb : ball (0:E n) r ⊆ (K:Set (E n)))
    (ho : (K : Set (E n)) ⊆ closedBall 0 R) {L : ℝ≥0}
    (hl : LipschitzWith L (gradient (potential K))) (hh : 0 < h)
    (ha : Controlled (potential K) α g) :
    (∫ z, ⟪curvature Y k z.2 (average (potential K) h α z.1),
      average (potential K) h α z.1⟫ ∂joint K) ≤
      sliceCost n k R L * ((r^(n+1))⁻¹ * (2^(2*k) * windowBound n *
        (reverseBound n * ∫ x, g x))) := by
  let H := Smoothing.gauge_potential hi hs he
  let := surf_finite hn (show (interior (K : Set (E n))).Nonempty from ⟨0,hi⟩)
  let v := average (potential K) h α
  let f := fun p : E n × ℝ => allowance (potential K) h g k (ψ K p.1 p.2)
  let μ := (surf K).prod (volume.restrict (Icc (1:ℝ) 2))
  let C := sliceCost n k R L
  have hc : 0 ≤ C := sliceCost_nonneg hR L
  obtain ⟨hg,hg'⟩ := H.allowance_integral hh k ha.measure ha.nonneg ha.integrable
  obtain ⟨hf,hf'⟩ := shell_integral_bound hn hi hs he hr hb hg (H.allowance_nonneg hh k ha.nonneg)
  have hu : Integrable f μ := hf
  have hp := ae_positive hn hi hs he k
  have hm := average_measurable_energy Y (H.average_measurable hh ha.measurable)
  rw [joint,integral_map (ae_pair hn ⟨0,hi⟩) hm.aestronglyMeasurable]
  refine (integral_mono_of_nonneg (hp.mono fun x hx => hx.2.inner_nonneg_left _)
    (hu.integral_prod_left.const_mul C) ?_).trans ?_
  · filter_upwards [hp,ae_frontier K,hu.prod_right_ae] with x hx hf hx'
    change ⟪curvature Y k x (v (normal K x)),v (normal K x)⟫ ≤
      C * ∫ t in Icc (1:ℝ) 2, f (x,t)
    unfold v
    rw [H.average_eq hh ha,← integral_const_mul]
    exact quadratic_average hx.2 (H.slice_integrable hh ha _) (hx'.const_mul C)
      (fun _ ht => slice_energy hi hs he hf hx.1 ht hh ha ho hl)
  · rw [integral_const_mul,← integral_prod _ hu]
    exact mul_le_mul_of_nonneg_left
      (hf'.trans (mul_le_mul_of_nonneg_left hg' (by positivity))) hc

theorem average_energy (n k : ℕ) [NeZero n] (hn : 2 ≤ n) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K Y : ConvexBody (E n)} {s : ℝ}, r ≤ s →
      K = Y+s • unitBall n → ball (0:E n) r ⊆ (K:Set (E n)) →
      (K:Set (E n)) ⊆ closedBall 0 R → ∀ {h : ℝ}, 0 < h →
      ∀ {α : E n → Form n k} {g : E n → ℝ}, Controlled (potential K) α g →
      (∫ z, ⟪curvature Y k z.2 (average (potential K) h α z.1),
        average (potential K) h α z.1⟫ ∂joint K) ≤ C * ∫ y, g y := by
  obtain ⟨L,hL⟩ := potential_lipschitz_ball n hr hR hr
  let C := sliceCost n k R L * ((r^(n+1))⁻¹ * (2^(2*k) * windowBound n * reverseBound n))
  refine ⟨|C|+1,by positivity,?_⟩
  intro K Y s hrs he hb ho h hh α g ha
  have hi : (0:E n) ∈ interior (K : Set (E n)) :=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds _ hr) hb)
  have eq : K = (Y+(s-r) • unitBall n)+r • unitBall n := by
    rw [he,add_assoc]
    congr 1
    apply SetLike.coe_injective
    rw [coe_add,coe_smul,coe_smul,coe_smul,← (unitBall n).convex.add_smul
      (sub_nonneg.mpr hrs) hr.le,sub_add_cancel]
  refine (bound_by_allowance hn hi (hr.trans_le hrs) he hr hR hb ho
    (hL K _ hb ho eq) hh ha).trans ?_
  have hp : 0 ≤ ∫ y, g y := integral_nonneg ha.nonneg
  refine le_trans (b := C * ∫ y, g y) ?_ (mul_le_mul_of_nonneg_right
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) hp)
  simp only [C,mul_assoc,le_refl]

end
end Dar.Gibbs
