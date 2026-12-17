module

public import Dar.ConeRadial
public import Dar.RollingNormal
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# Integration along rays of a convex body

The image of volume under the radial projection has density equal to
the support value divided by the dimension, relative to boundary area.
-/

open MeasureTheory Metric Convex ConvexBody Filter Set Topology
open scoped Pointwise ENNReal RealInnerProductSpace

namespace Dar.Boundary
open Competitor

variable {n : ℕ} {K : ConvexBody (E n)} {x : E n}


variable [NeZero n]

theorem cone_integrable (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (f : E n → ℝ) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x ∈ frontier (K : Set (E n)), ‖f x‖ ≤ C) :
    IntegrableOn (fun x => f (radial K x)) (K : Set (E n)) := by
  obtain ⟨C,hC⟩ := hb
  have h : Integrable (fun _ => C) (volume.restrict (K : Set (E n))) :=
    integrableOn_const K.isCompact.measure_lt_top.ne
  refine h.mono' (hf.comp (radial_measurable hi)).aestronglyMeasurable ?_
  have h₀ : ∀ᵐ x ∂volume, x ≠ (0 : E n) := by simp [ae_iff]
  filter_upwards [ae_restrict_of_ae h₀] with x hx
  exact hC _ (radial_mem_frontier hi hx)

private theorem radial_ray (hi : (0 : E n) ∈ interior (K : Set (E n))) (f : E n → ℝ)
    (u : U n) :
    ∫ r in Ioi (0 : ℝ), r ^ (n-1) •
      (K : Set (E n)).indicator (fun x => f (radial K x)) (r • u.val) =
        (n : ℝ)⁻¹ * (f (radialBoundaryMap (K : Set (E n)) u) *
          (radialFun (K : Set (E n)) u.val)^n) := by
  have hn : 1 ≤ n := NeZero.one_le
  let R := radialFun (K : Set (E n)) u.val
  let y := radialBoundaryMap (K : Set (E n)) u
  have hm : y ∈ frontier (K : Set (E n)) := (isOuterNormal_radialGaussMap K hi u).mem_frontier
  have hp : 0 < R := (isStarBody_of_isCompact_convex K.isCompact K.convex hi).radialFun_pos
    (ne_zero_of_mem_unit_sphere u)
  have he : radial K u.val = y := (radial_smul K u.val hp).symm.trans (radial_fixed hi hm)
  have hfun (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      r ^ (n-1) • (K : Set (E n)).indicator (fun x => f (radial K x)) (r • u.val) =
        (Iic R).indicator (fun r : ℝ => f y * r^(n-1)) r := by
    have hiff := smul_mem_iff_le_radialFun K.isCompact (K.convex.starConvex (interior_subset hi))
      (interior_subset hi) (ne_zero_of_mem_unit_sphere u) hr.out.le
    rw [smul_eq_mul]
    by_cases hm' : r • u.val ∈ (K : Set (E n))
    · rw [indicator_of_mem hm',indicator_of_mem (hiff.mp hm' : r ∈ Iic R),
        radial_smul K _ hr.out,he,mul_comm]
    · rw [indicator_of_notMem hm',indicator_of_notMem (fun h => hm' (hiff.mpr h)),mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hfun,setIntegral_indicator measurableSet_Iic,
    Ioi_inter_Iic,integral_const_mul,← intervalIntegral.integral_of_le hp.le,integral_pow,
    Nat.sub_add_cancel hn,show ((n-1 : ℕ) : ℝ) + 1 = (n : ℝ) by
      exact_mod_cast Nat.sub_add_cancel hn,zero_pow (NeZero.ne n),sub_zero]
  change f y * (R^n / n) = (n : ℝ)⁻¹ * (f y * R^n)
  ring

theorem cone_integral (hn : 2 ≤ n) (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (f : E n → ℝ) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x ∈ frontier (K : Set (E n)), ‖f x‖ ≤ C) :
    (∫ a in (K : Set (E n)), f (radial K a)) =
      (n : ℝ)⁻¹ * ∫ x, ⟪(normal K x).val,x⟫ * f x ∂surf K := by
  have hK := K.isCompact.measurableSet
  rw [← integral_indicator hK,TauCeti.integral_eq_integral_toSphere_integral_Ioi _
    ((cone_integrable hi f hf hb).integrable_indicator hK),
    show Module.finrank ℝ (E n) = n by simp [E],surf,
    setIntegral_frontier_eq_integral_radial hn K.isCompact K.convex hi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_differentiableAt_radialExt_of_finiteDimensional K hi] with u hu
  rw [radial_ray hi]
  let y := radialBoundaryMap (K : Set (E n)) u
  let v := normal K y
  have hv := normal_spec ⟨0,hi⟩ (isOuterNormal_radialGaussMap K hi u).mem_frontier
  have he : ⟪v.val,y⟫ = K.innerSupportFun v.val := by
    rw [real_inner_comm]
    exact (mem_bundle_iff.mpr hv).2
  have hp := (innerSupportFun_pos_iff hi).mpr (ne_zero_of_mem_unit_sphere v)
  rw [radialFun_pow_div_radialCosAngle_eq_div_innerSupportFun (by omega) K hi hu hv,he]
  change (n : ℝ)⁻¹ * (f y * _) = (n : ℝ)⁻¹ * (K.innerSupportFun v.val * f y * (_ / K.innerSupportFun v.val))
  field_simp

theorem ae_radial (hn : 2 ≤ n) (hi : (0 : E n) ∈ interior (K : Set (E n)))
    {p : E n → Prop} (hp : MeasurableSet {x | p x}) (ha : ∀ᵐ x ∂surf K, p x) :
    ∀ᵐ a ∂volume.restrict (K : Set (E n)), p (radial K a) := by
  classical
  let f := {x | p x}ᶜ.indicator (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hp.compl
  have hb : ∃ C : ℝ, ∀ x ∈ frontier (K : Set (E n)), ‖f x‖ ≤ C := by
    refine ⟨1,fun x _ => ?_⟩
    unfold f
    by_cases hx : p x <;> simp [hx]
  have hz := cone_integral hn hi f hf hb
  have he : (fun x => ⟪(normal K x).val,x⟫ * f x) =ᵐ[surf K] fun _ => 0 := by
    filter_upwards [ha] with x hx
    simp [f,hx]
  rw [integral_congr_ae he,integral_zero,mul_zero] at hz
  have hpos : ∀ x, 0 ≤ f x := fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have he' := (integral_eq_zero_iff_of_nonneg (fun a => hpos (radial K a))
    (cone_integrable hi f hf hb)).mp hz
  filter_upwards [he'] with a ha'
  by_contra hn'
  simp [f,hn'] at ha'

end Dar.Boundary
