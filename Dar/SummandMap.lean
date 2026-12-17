module

public import Dar.SurfaceChange
public import Dar.CurvatureIntegrable

@[expose] public section

/-!
# Transport by a summand with singleton supporting faces

For K with a ball summand and B with a unique supporting point P(u)
in each direction, addition of tB sends x to x + tP(N(x)). This is a
normal-preserving bijection of the two boundaries for every t ≥ 0.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal
namespace Dar.Boundary
open Competitor

variable {n : ℕ} {K B Y : ConvexBody (E n)} {x : E n} {u : U n} {s t : ℝ}
  {P : E n → E n} {c : ℝ≥0}

theorem interior_add_summand (hi : (0 : E n) ∈ interior (K : Set (E n))) (h₀ : 0 ∈ B) (t : ℝ) :
    (0 : E n) ∈ interior (↑(K+t • B) : Set (E n)) := by
  apply interior_mono _ hi
  rw [coe_add,coe_smul]
  exact fun x hx => ⟨x,hx,0,⟨0,h₀,smul_zero t⟩,add_zero x⟩

theorem parallel_add_summand (he : K = Y+s • unitBall n) (B : ConvexBody (E n)) (t : ℝ) :
    K+t • B = (Y+t • B)+s • unitBall n := by rw [he,add_right_comm]

theorem bundle_add_summand (hx : (u,x) ∈ bundle K) {y : E n} (hy : (u,y) ∈ bundle B)
    (ht : 0 ≤ t) : (u,x+t • y) ∈ bundle (K+t • B) := by
  constructor
  · change x+t • y ∈ (↑(K+t • B) : Set (E n))
    rw [coe_add,coe_smul]
    exact ⟨x,hx.1,_,⟨y,hy.1,rfl⟩,rfl⟩
  · change ⟪x+t • y,u.val⟫ = (K+t • B).innerSupportFun u.val
    rw [innerSupportFun_add,innerSupportFun_smul ht,inner_add_left,real_inner_smul_left]
    exact congrArg₂ (· + ·) hx.2 (congrArg (t * ·) hy.2)

theorem bundle_sub_summand
    (hu : ∀ u : U n, ∀ y, (u,y) ∈ bundle B → y = P u.val)
    (ht : 0 ≤ t) (hx : (u,x) ∈ bundle (K+t • B)) :
    (u,x-t • P u.val) ∈ bundle K := by
  have h : x ∈ (↑(K+t • B) : Set (E n)) := hx.1
  rw [coe_add,coe_smul] at h
  obtain ⟨y,hy,_,⟨z,hz,rfl⟩,rfl⟩ := h
  have he : ⟪y+t • z,u.val⟫ = (K+t • B).innerSupportFun u.val := hx.2
  rw [innerSupportFun_add,innerSupportFun_smul ht,inner_add_left,real_inner_smul_left] at he
  have hk := K.inner_le_innerSupportFun u.val hy
  have hb := B.inner_le_innerSupportFun u.val hz
  have h₁ : ⟪y,u.val⟫ = K.innerSupportFun u.val := by
    linarith only [hk,he,mul_le_mul_of_nonneg_left hb ht]
  have h₂ : t • z = t • P u.val := by
    rcases ht.eq_or_lt with rfl|ht
    · simp
    rw [hu u z ⟨hz,mul_left_cancel₀ ht.ne' (add_left_cancel (h₁ ▸ he))⟩]
  rw [←h₂,add_sub_cancel_right]
  exact ⟨hy,h₁⟩

variable [NeZero n]

/-- A measurable unit-valued extension of the normal off the core. -/
noncomputable def gaussDirection (Y : ConvexBody (E n)) (x : E n) : U n :=
  if hx : 0 < coreDist Y x then
    ⟨gauss Y x,mem_sphere_zero_iff_norm.mpr (norm_gauss hx)⟩ else normal Y 0

theorem gaussDirection_val (hx : 0 < coreDist Y x) : (gaussDirection Y x).val = gauss Y x := by
  simp [gaussDirection,hx]

theorem measurable_gaussDirection (Y : ConvexBody (E n)) : Measurable (gaussDirection Y) := by
  have hm : Measurable (gauss Y) :=
    (coreDist_continuous Y).measurable.inv.smul (residual_lipschitz Y).continuous.measurable
  have he (x) : (gaussDirection Y x).val =
      if 0 < coreDist Y x then gauss Y x else (normal Y 0).val := by
    unfold gaussDirection; split <;> simp_all
  have h : Measurable (fun x => (gaussDirection Y x).val) := by
    simp_rw [he]
    exact Measurable.ite (isOpen_lt continuous_const (coreDist_continuous Y)).measurableSet
      hm measurable_const
  exact h.subtype_mk

theorem gaussDirection_on_frontier (hi : (interior (K : Set (E n))).Nonempty)
    (hs : 0 < s) (he : K = Y+s • unitBall n) (hx : x ∈ frontier (K : Set (E n))) :
    gaussDirection Y x = normal K x := by
  subst K
  have hb := mem_bundle_iff.mpr (normal_spec hi hx)
  have h₀ : 0 < coreDist Y x := by rw [coreDist_eq hs.le hb]; exact hs
  exact Subtype.ext ((gaussDirection_val h₀).trans (gauss_eq hs hb))

noncomputable def summandMap (Y : ConvexBody (E n)) (P : E n → E n) (t : ℝ) (x : E n) : E n :=
  x + t • P (gaussDirection Y x).val

theorem summandMap_normal (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n)
    (h₀ : 0 ∈ B) (hP : ∀ u : U n, (u,P u.val) ∈ bundle B)
    (ht : 0 ≤ t) (hx : x ∈ frontier (K : Set (E n))) :
    normal (K+t • B) (summandMap Y P t x) = normal K x := by
  apply normal_eq_of_bundle ⟨0,interior_add_summand hi h₀ t⟩
    ⟨s,Y+t • B,hs,parallel_add_summand he B t⟩
  rw [summandMap,gaussDirection_on_frontier ⟨0,hi⟩ hs he hx]
  exact bundle_add_summand (mem_bundle_iff.mpr (normal_spec ⟨0,hi⟩ hx)) (hP _) ht

theorem summandMap_bijOn (hi : (0 : E n) ∈ interior (K : Set (E n)))
    (hs : 0 < s) (he : K = Y+s • unitBall n)
    (h₀ : 0 ∈ B) (hP : ∀ u : U n, (u,P u.val) ∈ bundle B)
    (hu : ∀ u : U n, ∀ y, (u,y) ∈ bundle B → y = P u.val)
    (ht : 0 ≤ t) :
    BijOn (summandMap Y P t) (frontier (K : Set (E n))) (frontier (↑(K+t • B) : Set (E n))) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rw [summandMap,gaussDirection_on_frontier ⟨0,hi⟩ hs he hx]
    exact (mem_bundle_iff.mp (bundle_add_summand
      (mem_bundle_iff.mpr (normal_spec ⟨0,hi⟩ hx)) (hP _) ht)).mem_frontier
  · intro x hx y hy h
    have h' := congrArg (normal (K+t • B)) h
    rw [summandMap_normal hi hs he h₀ hP ht hx,summandMap_normal hi hs he h₀ hP ht hy] at h'
    rw [summandMap,summandMap,gaussDirection_on_frontier ⟨0,hi⟩ hs he hx,
      gaussDirection_on_frontier ⟨0,hi⟩ hs he hy,h'] at h
    exact add_right_cancel h
  · intro x hx
    have hm := bundle_sub_summand hu ht
      (mem_bundle_iff.mpr (normal_spec ⟨0,interior_add_summand hi h₀ t⟩ hx))
    have hf := (mem_bundle_iff.mp hm).mem_frontier
    refine ⟨_,hf,?_⟩
    rw [summandMap,gaussDirection_on_frontier ⟨0,hi⟩ hs he hf,
      normal_eq_of_bundle ⟨0,hi⟩ ⟨s,Y,hs,he⟩ hm,sub_add_cancel]


theorem summandMap_measurable (Y : ConvexBody (E n)) (hl : LipschitzOnWith c P (U n))
    (t : ℝ) : Measurable (summandMap Y P t) := by
  have h : Continuous (fun u : U n => P u.val) :=
    hl.continuousOn.comp_continuous continuous_subtype_val fun u => u.property
  exact measurable_id.add ((show Measurable (fun _ : E n => t) from measurable_const).smul (h.measurable.comp (measurable_gaussDirection Y)))

theorem summandMap_lip (hi : (interior (K : Set (E n))).Nonempty) (hs : 0 < s)
    (he : K = Y+s • unitBall n) (hl : LipschitzOnWith c P (U n)) (t : ℝ) :
    LipschitzOnWith (1 + ‖t‖₊ * (c * ‖s⁻¹‖₊)) (summandMap Y P t) (frontier (K : Set (E n))) := by
  have h : LipschitzOnWith ‖s⁻¹‖₊ (fun x => (gaussDirection Y x).val)
      (frontier (K : Set (E n))) := by
    subst K
    intro x hx y hy
    dsimp only
    rw [gaussDirection_on_frontier hi hs rfl hx,gaussDirection_on_frontier hi hs rfl hy,
      ← rollingNormal_on_frontier hs hi hx,← rollingNormal_on_frontier hs hi hy]
    exact rollingNormal_lipschitz Y s x y
  have hl' := hl.comp h (fun x _ => (gaussDirection Y x).property)
  apply LipschitzWith.id.lipschitzOnWith.add
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm,←smul_sub,norm_smul,NNReal.coe_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [←dist_eq_norm]; exact hl'.dist_le_mul x hx y hy)
    (norm_nonneg _)

theorem hasFDerivAt_summandMap (hx : 0 < coreDist Y x)
    (hd : DifferentiableAt ℝ (gauss Y) x) {R : E n → E n →L[ℝ] E n}
    (hP : ∀ u : U n, HasFDerivAt P (R u.val) u.val) (t : ℝ) :
    HasFDerivAt (summandMap Y P t)
      (ContinuousLinearMap.id ℝ (E n) + t • (R (gaussDirection Y x).val).comp (shape Y x)) x := by
  have hp := hP (gaussDirection Y x)
  rw [gaussDirection_val hx] at hp ⊢
  have hf := (hasFDerivAt_id x).fun_add ((hp.comp x hd.hasFDerivAt).fun_const_smul t)
  apply hf.congr_of_eventuallyEq
  filter_upwards [(coreDist_continuous Y).continuousAt.eventually_const_lt hx] with y hy
  rw [summandMap,gaussDirection_val hy]; rfl

end Dar.Boundary
