module

public import Dar.ChartBarycentric

@[expose] public section

/-!
# Propagation of null sets between parallel sections

If the projected area of a family of normals is zero on almost every
section, it is zero at every parameter interior to all the projected
faces. Apply the midpoint comparison on a countable dense family of
good sections.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped Pointwise RealInnerProductSpace NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor

variable {n j : ℕ} {F : Frame n j} {K L Y : ConvexBody (E n)}
  {u : U n} {a b s : ℝ} {t q : F.Vᗮ} {A : Set (U n)}

theorem split_add {Z : ConvexBody (E n)} (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1) :
    a • K + b • L + Z = a • (K+Z) + b • (L+Z) := by
  apply eq_iff_forall_innerSupportFun_sphere_eq.mpr
  intro u
  simp only [innerSupportFun_add,innerSupportFun_smul ha.le,innerSupportFun_smul hb.le]
  linear_combination -Z.innerSupportFun u.val * hab

theorem split_self (K : ConvexBody (E n)) (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1) :
    a • K + b • K = K := by
  apply eq_iff_forall_innerSupportFun_sphere_eq.mpr
  intro u
  rw [innerSupportFun_add,innerSupportFun_smul ha.le,innerSupportFun_smul hb.le,←add_mul,hab,one_mul]

theorem mass_null (ha : MeasurableSet A) {e : U n} (he : ∀ u ∈ A, 0 < ⟪u.val,e.val⟫)
    (hm : mass K e A = 0) : areaMeasure (n-1) K A = 0 := by
  let f := fun u : U n => ⟪u.val,e.val⟫
  have hc : Continuous f := by unfold f; fun_prop
  have hd : IntegrableOn f A (areaMeasure (n-1) K) :=
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)).integrableOn
  have h₁ : 0 ≤ᵐ[(areaMeasure (n-1) K).restrict A] f := by
    filter_upwards [ae_restrict_mem ha] with u hu
    exact (he u hu).le
  by_contra h
  have hp : 0 < (areaMeasure (n-1) K).restrict A (Function.support f) := by
    rw [Measure.restrict_apply' ha,inter_eq_self_of_subset_right
      (show A ⊆ Function.support f from fun u hu => (he u hu).ne')]
    exact pos_iff_ne_zero.mpr h
  exact (ENNReal.ofReal_pos.mpr ((integral_pos_iff_support_of_nonneg_ae h₁ hd).mpr hp)).ne' hm

namespace Frame
variable [NeZero j]

theorem compare_midpoint (hj : 2 ≤ j) (ht : F.Active K t) (hq : F.Active K q)
    (ha : MeasurableSet A) (he : ∀ u ∈ A, 0 < ⟪u.val,F.axis.val⟫)
    (hd : InjOn F.direction A) (hi : ∀ u ∈ A, InjOn F.index (exposed K u))
    (hr : ∀ u ∈ A, u ∈ F.reaches K t ∧ u ∈ F.reaches K q)
    (Z : ConvexBody (E j)) :
    ENNReal.ofReal (((1:ℝ)/2)^(j-1)) •
        (areaMeasure (j-1) (F.body K t + Z)).restrict (F.direction '' A) ≤
      (areaMeasure (j-1) (F.body K ((1/2:ℝ) • t + (1/2:ℝ) • q) + Z)).restrict
        (F.direction '' A) := by
  have hm := ha.image_of_continuousOn_injOn
    (F.continuousOn_direction.mono fun u hu => (F.direction_pos (he u hu)).1) hd
  have h : (0:ℝ)<1/2 := by norm_num
  have h' : (1:ℝ)/2+1/2=1 := by norm_num
  have hw := ht.weighted_area hq hj h h hm (by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨u,rfl,(hr u hu).1,(hr u hu).2,by rw [split_self _ h h h']; exact hi u hu⟩) Z
  rw [split_self _ h h h',split_add h h h'] at hw
  rw [hw,← Measure.restrict_smul,← Cut.areaMeasure_smul (by omega) _ h]
  have hi' : (interior (↑((1/2:ℝ) • (F.body K t + Z)) : Set (E j))).Nonempty := by
    rw [coe_smul,interior_smul₀ h.ne']
    exact (Ellipsoid.full_add ht.body_full Z).smul_set
  have hu := joint_mono hj hi' ((1/2:ℝ) • (F.body K q + Z))
  rw [joint_fst hj hi',joint_fst hj (Ellipsoid.full_add hi' _)] at hu
  exact Measure.restrict_mono Subset.rfl hu

theorem null_from_dense (hj : 2 ≤ j) (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (ha : MeasurableSet A) (he : ∀ u ∈ A, 0 < ⟪u.val,F.axis.val⟫)
    (hd : InjOn F.direction A) (hi : ∀ u ∈ A, InjOn F.index (exposed K u))
    (hr : ∀ u ∈ A, t ∈ interior (F.foot K u)) {Z : ConvexBody (E j)}
    (hm : ∀ᵐ q : F.Vᗮ, mass (F.body K q + Z) F.vertical (F.represented K A q) = 0) :
    areaMeasure (j-1) (F.body K t + Z) (F.direction '' A) = 0 := by
  obtain ⟨D,hD,hc,hd'⟩ := (Measure.dense_of_ae hm).exists_countable_dense_subset
  let B := fun q : F.Vᗮ => A ∩ F.reaches K ((2:ℝ) • q - t)
  have hh : F.direction '' A ⊆ ⋃ q : D, F.direction '' B q := by
    rintro _ ⟨u,hu,rfl⟩
    have hh : Continuous (fun y : F.Vᗮ => (2:ℝ) • y - t) := by fun_prop
    obtain ⟨q,hq,hq'⟩ := hd'.exists_mem_open
      (isOpen_interior.preimage hh) ⟨t,by simpa [two_smul] using hr u hu⟩
    exact mem_iUnion.mpr ⟨⟨q,hq⟩,u,⟨hu,(F.foot_mem K u _).mp (interior_subset hq')⟩,rfl⟩
  let := hc.to_subtype
  apply measure_mono_null hh
  apply measure_iUnion_null
  rintro ⟨q,hq⟩
  change areaMeasure _ _ (F.direction '' B q) = 0
  obtain h₀ | ⟨u,hu⟩ := (B q).eq_empty_or_nonempty
  · simp [h₀]
  have hB := ha.inter (F.closed_reaches K ((2:ℝ) • q-t)).measurableSet
  have hpr : ∀ v ∈ B q, v ∈ F.reaches K t ∧ v ∈ F.reaches K ((2:ℝ) • q-t) :=
    fun v hv => ⟨(F.foot_mem K v _).mp (interior_subset (hr v hv.1)),hv.2⟩
  have heq : (1/2:ℝ) • t + (1/2:ℝ) • ((2:ℝ) • q-t) = q := by module
  have h₀ : ∀ p, u ∈ F.reaches K p → F.Active K p := by
    rintro _ ⟨y,hy⟩
    exact active_of_bundle hs hk hy (F.direction_pos (he u hu.1)).1
  have hcmp := compare_midpoint hj (h₀ _ (hpr u hu).1) (h₀ _ (hpr u hu).2)
    hB (fun v hv => he v hv.1) (hd.mono inter_subset_left) (fun v hv => hi v hv.1) hpr Z
  rw [heq] at hcmp
  have hsub : F.direction '' B q ⊆ F.represented K A q := by
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨v,⟨hv.1,(F.foot_mem K v _).mp ?_⟩,rfl⟩
    rw [← heq]
    exact F.convex_foot K v (interior_subset (hr v hv.1)) ((F.foot_mem K v _).mpr hv.2)
      (by norm_num) (by norm_num) (by norm_num)
  have hz := measure_mono_null hsub (mass_null (F.measurable_represented K q ha he hd)
    (F.represented_pos K q he) (hD hq))
  have hl := hcmp univ
  rw [smul_apply,Measure.restrict_apply_univ,Measure.restrict_apply_univ,
    smul_eq_mul,hz,nonpos_iff_eq_zero,mul_eq_zero] at hl
  exact hl.resolve_left (ENNReal.ofReal_pos.mpr (by positivity)).ne'

end Frame
end Dar.Boundary.Chart
