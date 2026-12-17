module

public import Dar.ConeIntegral
public import Dar.GaugePotential
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

/-!
# Polar coordinates adapted to a radial parameter

The chart sends each boundary point x and positive parameter t to
t times a positive multiple of x. The density is obtained from
ordinary polar coordinates and the surface area formula.
-/

open MeasureTheory Metric Convex ConvexBody Filter Set Topology
open scoped Pointwise ENNReal RealInnerProductSpace

namespace Dar.Boundary

open Competitor

noncomputable section

variable {n : ℕ} [NeZero n] {K Y : ConvexBody (E n)} {a b s : ℝ}

structure RadialParameter (K : ConvexBody (E n)) where
  height : E n → ℝ
  scale : E n → ℝ
  level : E n → ℝ
  height_cont : Continuous height
  scale_cont : Continuous scale
  level_cont : Continuous level
  height_eq : ∀ x ∈ frontier (K : Set (E n)), height x = ⟪(normal K x).val,x⟫
  scale_pos : ∀ x ∈ frontier (K : Set (E n)), 0 < scale x
  level_eq : ∀ x ∈ frontier (K : Set (E n)), ∀ t : ℝ, 0 < t → level ((t*scale x) • x) = t

namespace RadialParameter

variable (P : RadialParameter K)

def band (a b : ℝ) := P.level ⁻¹' Icc a b

def push (p : E n × ℝ) := (p.2 * P.scale p.1) • p.1

def jac (p : E n × ℝ) := P.height p.1 * P.scale p.1 ^ n * p.2 ^ (n-1)

def base (K : ConvexBody (E n)) (a b : ℝ) := (surf K).prod (volume.restrict (Icc a b))

theorem push_cont : Continuous P.push :=
  (continuous_snd.mul (P.scale_cont.comp continuous_fst)).smul continuous_fst

theorem jac_cont : Continuous P.jac :=
  ((P.height_cont.comp continuous_fst).mul
    ((P.scale_cont.comp continuous_fst).pow _)).mul (continuous_snd.pow _)

private theorem scale_integral {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioi (0:ℝ), f r) =
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal c * f (t*c) := by
  have him : (fun t => t*c) '' Ioi (0:ℝ) = Ioi (0:ℝ) := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact mul_pos hx.out hc
    · exact fun h => ⟨t/c,div_pos h.out hc,div_mul_cancel₀ _ hc.ne'⟩
  have hd (t : ℝ) (_ : t ∈ Ioi (0:ℝ)) :
      HasDerivWithinAt (fun r => r*c) c (Ioi (0:ℝ)) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const c).hasDerivWithinAt (s := Ioi 0)
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd
    (fun _ _ _ _ he => mul_right_cancel₀ hc.ne' he) f
  rwa [him,abs_of_pos hc] at h

theorem ray_identity (ha : 0 < a) {u : E n} {R : ℝ} (hR : 0 < R)
    (hx : R • u ∈ frontier (K : Set (E n))) (hh : 0 < P.height (R • u))
    (f : E n → ℝ≥0∞) :
    (∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r^(n-1)) * (P.band a b).indicator f (r • u)) =
      (∫⁻ t in Icc a b, ENNReal.ofReal (P.jac (R • u,t)) * f (P.push (R • u,t))) *
        ENNReal.ofReal (R^n / P.height (R • u)) := by
  let x := R • u
  let c := P.scale x
  have hc := P.scale_pos x hx
  have hi : Icc a b ⊆ Ioi (0:ℝ) := fun _ h => ha.trans_le h.1
  rw [scale_integral (mul_pos hc hR),← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  let g (t : ℝ) := ENNReal.ofReal (P.jac (x,t)) * f (P.push (x,t)) *
    ENNReal.ofReal (R^n / P.height x)
  have ht : (∫⁻ t in Icc a b, g t) = ∫⁻ t in Ioi (0:ℝ), (Icc a b).indicator g t := by
    rw [setLIntegral_indicator measurableSet_Icc,inter_eq_self_of_subset_left hi]
  refine Eq.trans ?_ ht.symm
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  have hp : 0 < t := ht'
  have he : (t*(c*R)) • u = P.push (x,t) := by
    rw [push,smul_smul,mul_assoc]
  have hm : P.push (x,t) ∈ P.band a b ↔ t ∈ Icc a b := by
    rw [band,mem_preimage,push,P.level_eq x hx t hp]
  change ENNReal.ofReal (c*R) * (ENNReal.ofReal ((t*(c*R))^(n-1)) *
    (P.band a b).indicator f ((t*(c*R)) • u)) = _
  rw [he]
  by_cases h : t ∈ Icc a b
  · rw [indicator_of_mem h,indicator_of_mem (hm.mpr h)]
    have hn : 0 < n := NeZero.pos n
    have h₀ : 0 < P.height x := hh
    have h₁ : 0 < c := hc
    have hj : 0 < P.jac (x,t) := mul_pos (mul_pos h₀ (pow_pos h₁ _)) (pow_pos hp _)
    have heq : c*R * (t*(c*R))^(n-1) = P.jac (x,t) * (R^n / P.height x) := by
      change c*R * (t*(c*R))^(n-1) = P.height x * c^n * t^(n-1) * (R^n / P.height x)
      rw [mul_pow,mul_pow,show c^n = c^(n-1) * c by rw [← pow_succ,Nat.sub_add_cancel hn],
        show R^n = R^(n-1) * R by rw [← pow_succ,Nat.sub_add_cancel hn]]
      field_simp
    unfold g
    rw [← mul_assoc,← ENNReal.ofReal_mul (mul_pos h₁ hR).le,heq,
      ENNReal.ofReal_mul hj.le,mul_right_comm]
  · rw [indicator_of_notMem h,indicator_of_notMem (mt hm.mp h),mul_zero,mul_zero]

theorem transport (hn : 2 ≤ n) (hi : (0:E n) ∈ interior (K : Set (E n)))
    (ha : 0 < a) (b : ℝ) :
    ((base K a b).withDensity (fun p => ENNReal.ofReal (P.jac p))).map P.push =
      volume.restrict (P.band a b) := by
  have hb : MeasurableSet (P.band a b) := P.level_cont.measurable measurableSet_Icc
  have hj := P.jac_cont.measurable.ennreal_ofReal
  have hg := P.push_cont.measurable
  suffices h : ∀ f : E n → ℝ≥0∞, Measurable f →
      (∫⁻ y, f y ∂((base K a b).withDensity (fun p => ENNReal.ofReal (P.jac p))).map P.push) =
        ∫⁻ y in P.band a b, f y by
    ext T hT
    simpa only [lintegral_indicator hT,lintegral_const,one_mul,Measure.restrict_apply_univ] using
      h (T.indicator (fun _ => 1)) (measurable_const.indicator hT)
  intro f hf
  let w (p : E n × ℝ) := ENNReal.ofReal (P.jac p) * f (P.push p)
  have hw : Measurable w := hj.mul (hf.comp hg)
  rw [lintegral_map hf hg,lintegral_withDensity_eq_lintegral_mul _ hj
    (show Measurable (fun p => f (P.push p)) from hf.comp hg),
    ← lintegral_indicator hb,TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
      (hf.indicator hb),show Module.finrank ℝ (E n) = n by simp [E]]
  change (∫⁻ p, w p ∂(surf K).prod (volume.restrict (Icc a b))) = _
  rw [lintegral_prod w hw.aemeasurable,surf,
    setLIntegral_frontier_eq_lintegral_radial hn K.isCompact K.convex hi hw.lintegral_prod_right]
  apply lintegral_congr_ae
  filter_upwards [ae_differentiableAt_radialExt_of_finiteDimensional K hi] with u hu
  let x := radialBoundaryMap (K : Set (E n)) u
  have hx : x ∈ frontier (K : Set (E n)) := (isOuterNormal_radialGaussMap K hi u).mem_frontier
  have h₀ := normal_spec ⟨0,hi⟩ hx
  have hh : P.height x = K.innerSupportFun (normal K x).val := by
    rw [P.height_eq x hx,real_inner_comm]
    exact (mem_bundle_iff.mpr h₀).2
  have hp : 0 < P.height x := by rw [P.height_eq x hx]; exact normal_inner_pos hi hx
  have hR := (isStarBody_of_isCompact_convex K.isCompact K.convex hi).radialFun_pos
    (ne_zero_of_mem_unit_sphere u)
  rw [radialFun_pow_div_radialCosAngle_eq_div_innerSupportFun (by omega) K hi hu h₀,← hh]
  exact (P.ray_identity (b := b) ha hR hx hp f).symm

end RadialParameter

end

end Dar.Boundary
