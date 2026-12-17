module

public import Dar.GaugeFamily
public import Dar.GibbsAngular
public import Dar.RayForm

@[expose] public section

/-!
# The normal direction and the mixed test on a moving annulus
-/

open Module Set Filter Topology MeasureTheory Metric ConvexBody InnerProductSpace
open scoped RealInnerProductSpace NNReal Pointwise

namespace Dar.Boundary.Smoothing
open Competitor Gibbs

variable {n k : ℕ} [NeZero n] {I : Type} [TopologicalSpace I]
    {K : I → ConvexBody (E n)} {r R : ℝ}

omit [NeZero n] in
theorem support_pair_continuous :
    Continuous (fun p : ConvexBody (E n) × U n => Competitor.h p.1 p.2) := by
  apply continuous_prod_of_continuous_lipschitzWith _ 1
  · exact fun A => Convex.continuous_innerSupportFun_sphere A
  intro u
  apply LipschitzWith.of_dist_le_mul
  intro A B
  rw [Real.dist_eq,NNReal.coe_one,one_mul]
  exact abs_innerSupportFun_sphere_sub_le_dist A B u

namespace Family
variable (P : Family K r R)
include P

theorem level_bound (i : I) (y : E n) :
    (R⁻¹^2/2) * ‖y‖ ≤ ‖gradient (Boundary.potential (K i)) y‖ := by
  rcases eq_or_ne y 0 with rfl|hy
  · simp
  have h := (P.potential i).minimizes y 0
  rw [potential_zero,inner_zero_right] at h
  have hh := real_inner_le_norm (gradient (Boundary.potential (K i)) y) y
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hy)
  rw [mul_assoc,← sq]
  linarith only [P.parameter.lower i y,h,hh]

theorem level_ne (i : I) {y : E n} (hy : y ≠ 0) :
    gradient (Boundary.potential (K i)) y ≠ 0 :=
  norm_pos_iff.mp ((mul_pos P.parameter.positive (norm_pos_iff.mpr hy)).trans_le
    (P.level_bound i y))

theorem norm_bound (i : I) (y : E n) {b : ℝ}
    (hy : ‖gradient (Boundary.potential (K i)) y‖ ≤ b) : ‖y‖ ≤ b/(R⁻¹^2/2) :=
  (le_div_iff₀ P.parameter.positive).mpr ((mul_comm _ _).trans_le ((P.level_bound i y).trans hy))

theorem direction_continuousAt {p : I × E n} (hp : p.2 ≠ 0) :
    ContinuousAt (fun x : I × E n => normal (K x.1) (Boundary.radial (K x.1) x.2)) p := by
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  have hc := P.gradient_continuous.continuousAt (x:=p)
  refine ((hc.norm.inv₀ (norm_ne_zero_iff.mpr (P.level_ne p.1 hp))).smul hc).congr ?_
  filter_upwards [continuous_snd.continuousAt.eventually (eventually_ne_nhds hp)] with x hx
  obtain ⟨_,h⟩ := P.rounded x.1
  exact rayGauss_eq (P.origin x.1) P.small h hx

theorem gauge_continuous :
    Continuous (fun p : I × E n => gauge (K p.1 : Set (E n)) p.2) := by
  have he (p : I × E n) :
      gauge (K p.1 : Set (E n)) p.2 =
        Real.sqrt ⟪gradient (Boundary.potential (K p.1)) p.2,p.2⟫ := by
    by_cases hp : p.2 = 0
    · simp [hp]
    obtain ⟨_,h⟩ := P.rounded p.1
    have hg := radial_gauge_pos (P.origin p.1) hp
    have hx := radial_mem_frontier (P.origin p.1) hp
    have hh := normal_inner_pos (P.origin p.1) hx
    have hr := gradient_ray (P.origin p.1) P.small h hx hg
    have hz := gauge_radial (P.origin p.1) hp
    rw [hz] at hr
    have hu := real_inner_smul_right (normal (K p.1) (Boundary.radial (K p.1) p.2)).val
      (Boundary.radial (K p.1) p.2) (gauge (K p.1 : Set (E n)) p.2)
    rw [hz] at hu
    rw [hr,real_inner_smul_left,hu]
    symm
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos hg).mpr
    field_simp
  exact (P.gradient_continuous.inner continuous_snd).sqrt.congr fun p => (he p).symm

set_option maxHeartbeats 800000 in
theorem shell_continuous {ξ : U n → Blade n k} (hξ : Continuous ξ) :
    ContinuousOn (fun p : I × E n => shellTest (K p.1) ξ p.2)
      {p | p.2 ∈ annulus (K p.1) 1 2} := by
  intro p hp
  have hy : p.2 ≠ 0 := by
    intro hy
    have h : 1 ≤ ‖gradient (Boundary.potential (K p.1)) p.2‖ := hp.1
    norm_num [hy,gradient_zero] at h
  have hu := P.direction_continuousAt (p:=p) hy
  have hc := support_pair_continuous.continuousAt.comp
    ((P.continuous.comp continuous_fst).continuousAt.prodMk hu)
  have h₁ := P.gauge_continuous.continuousAt (x:=p)
  have h₂ := (radial_gauge_pos (P.origin p.1) hy).ne'
  have h₃ := (P.small.trans_le (P.small_support p.1
    (normal (K p.1) (Boundary.radial (K p.1) p.2)))).ne'
  have hv := ((continuous_exteriorPower (V:=E n) k).comp
    (angular_continuous n)).continuousAt.comp hu
  have hw := ((prepend n k).continuous.comp continuous_snd).continuousAt.clm_apply
    (hv.clm_apply (hξ.continuousAt.comp hu))
  exact ((((h₁.pow k).div (h₁.pow n) (pow_ne_zero _ h₂)).div hc h₃).smul hw).continuousWithinAt

theorem annulus_null (hn : 2 ≤ n) (i : I) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ y ∂volume, ‖gradient (Boundary.potential (K i)) y‖ ≠ a := by
  obtain ⟨_,he⟩ := P.rounded i
  have ht : ∀ᵐ y ∂volume.restrict (annulus (K i) a a), False := by
    apply (ψ_ae_iff hn (P.origin i) P.small he ha le_rfl
      (p:=fun _ => False) (by simp)).mpr
    rw [Icc_self,Measure.restrict_eq_zero.mpr (measure_singleton a)]
    simp
  rw [ae_iff] at ht ⊢
  simpa only [annulus,Icc_self,mem_singleton_iff,not_not,not_false_eq_true,ofPred_true,
    Measure.restrict_apply_univ] using ht

theorem patch_open {O : Set (U n)} (ho : IsOpen O) :
    IsOpen {p : I × E n | ‖gradient (Boundary.potential (K p.1)) p.2‖ ∈ Ioo (1/2:ℝ) 3 ∧
      normal (K p.1) (Boundary.radial (K p.1) p.2) ∈ O} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨hp,hu⟩
  have hy : p.2 ≠ 0 := by intro h; norm_num [h,gradient_zero] at hp
  filter_upwards [(P.gradient_continuous.norm.tendsto p).eventually
    (isOpen_Ioo.mem_nhds hp),(P.direction_continuousAt (p:=p) hy).eventually
      (ho.mem_nhds hu)] with q hq hq' using ⟨hq,hq'⟩

end Family
end Dar.Boundary.Smoothing
