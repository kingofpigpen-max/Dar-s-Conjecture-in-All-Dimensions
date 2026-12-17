module

public import Dar.CommonCharts

@[expose] public section

/-!
# Shape in directions parallel to a face

The Gauss map is constant on each segment in the face. Thus the
derivative annihilates all its directions, also at a differentiable
endpoint of such a segment. On a facet the normal contributes the
last direction in the kernel.
-/

open Module MeasureTheory Set ConvexBody Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace Dar.Boundary
open Competitor

variable {n k : ℕ} {s : ℝ} {A K L : ConvexBody (E n)} {u : U n} {x : E n}

theorem shape_segment (hs : 0 < s) (he : K = A+s • unitBall n)
    (hx : (u,x) ∈ bundle K) {y : E n} (hy : y ∈ exposed K u)
    (hd : DifferentiableAt ℝ (gauss A) x) : shape A x (y-x) = 0 := by
  subst K
  let v := y-x
  let f := fun t : ℝ => gauss A (x+t • v)
  have h₀ : HasDerivAt f (shape A x v) 0 := by
    have h : HasFDerivAt (gauss A) (shape A x) (x+(0:ℝ) • v) := by
      rw [zero_smul,add_zero]
      exact hd.hasFDerivAt
    exact h.comp_hasDerivAt (f := fun t : ℝ => x+t • v) _ (Prekopa.line_deriv x v 0)
  have h₁ : HasDerivWithinAt f 0 (Ici 0) 0 := by
    apply (hasDerivAt_const (0:ℝ) u.val).hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin,
        eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0:ℝ)<1 from one_pos))]
        with t ht ht'
      have h := Face.convex_exposed _ u (show x ∈ exposed _ _ from hx) hy
        (sub_nonneg.mpr (le_of_lt ht')) ht (sub_add_cancel _ _)
      rw [show (1-t) • x + t • y = x + t • v by unfold v; module] at h
      exact gauss_eq hs h
    · simp only [f,zero_smul,add_zero]
      exact gauss_eq hs hx
  exact (h₀.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (h₁.derivWithin (uniqueDiffWithinAt_Ici 0))

theorem direction_ker (hs : 0 < s) (he : K = A+s • unitBall n)
    (hx : (u,x) ∈ bundle K) (hd : DifferentiableAt ℝ (gauss A) x) :
    (affineSpan ℝ (exposed K u)).direction ≤ LinearMap.ker (shape A x).toLinearMap := by
  rw [direction_affineSpan,vectorSpan,Submodule.span_le]
  rintro _ ⟨y,hy,z,hz,rfl⟩
  change shape A x (y-z) = 0
  rw [← sub_sub_sub_cancel_right y z x,map_sub,shape_segment hs he hx hy hd,
    shape_segment hs he hx hz hd,sub_self]

theorem direction_sum (hl : HasPart L K) (u : U n) :
    (affineSpan ℝ (exposed (K+L) u)).direction ≤ (affineSpan ℝ (exposed K u)).direction := by
  have hm (y z : E n) (hy : y ∈ exposed L u) (hz : z ∈ exposed L u) :
      y-z ∈ vectorSpan ℝ (exposed K u) := by
    obtain ⟨a,ha,Y,rfl⟩ := hl
    obtain ⟨w,hw,hw'⟩ := Y.exists_mem_inner_eq_innerSupportFun u.val
    have hv (v) (hv : v ∈ exposed L u) : w+a • v ∈ exposed (Y+a • L) u := by
      rw [Chart.exposed_add,Chart.exposed_smul L u ha]
      exact ⟨w,⟨hw,hw'⟩,_,⟨v,hv,rfl⟩,rfl⟩
    have hh : w+a • y - (w+a • z) ∈ vectorSpan ℝ (exposed (Y+a • L) u) :=
      vsub_mem_vectorSpan ℝ (hv y hy) (hv z hz)
    rw [add_sub_add_left_eq_sub,← smul_sub] at hh
    simpa only [inv_smul_smul₀ ha.ne'] using
      (vectorSpan ℝ (exposed (Y+a • L) u)).smul_mem a⁻¹ hh
  rw [direction_affineSpan,direction_affineSpan,Chart.exposed_add,vectorSpan,
    Submodule.span_le]
  rintro _ ⟨_,⟨a,ha,b,hb,rfl⟩,_,⟨c,hc,d,hd,rfl⟩,rfl⟩
  change a+b-(c+d) ∈ vectorSpan ℝ (exposed K u)
  rw [add_sub_add_comm]
  exact Submodule.add_mem _ (vsub_mem_vectorSpan ℝ ha hc) (hm _ _ hb hd)

theorem normal_not_direction (K : ConvexBody (E n)) (u : U n) :
    u.val ∉ (affineSpan ℝ (exposed K u)).direction := by
  have h : (affineSpan ℝ (exposed K u)).direction ≤ LinearMap.ker (innerₗ _ u.val) := by
    rw [direction_affineSpan,vectorSpan,Submodule.span_le]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    change ⟪u.val,x-y⟫ = 0
    rw [real_inner_comm,inner_sub_left,hx.2,hy.2,sub_self]
  intro hu
  have he := inner_self_eq_zero (𝕜 := ℝ) |>.mp (show ⟪u.val,u.val⟫ = 0 from h hu)
  have hn := mem_sphere_zero_iff_norm.mp u.property
  simp [he] at hn

theorem shape_facet (hs : 0 < s) (he : K = A+s • unitBall n) (hl : HasPart L K)
    (hx : (u,x) ∈ bundle K) (hd : DifferentiableAt ℝ (gauss A) x)
    (hf : finrank ℝ (affineSpan ℝ (exposed (K+L) u)).direction = n-1) :
    shape A x = 0 := by
  have hu : u.val ∈ LinearMap.ker (shape A x).toLinearMap := by
    subst K
    change shape A x u.val = 0
    rw [← gauss_eq hs hx]
    exact shape_normal (by rw [coreDist_eq hs.le hx]; exact hs) hd
  have hlt : (affineSpan ℝ (exposed (K+L) u)).direction <
      LinearMap.ker (shape A x).toLinearMap :=
    lt_of_le_not_ge ((direction_sum hl u).trans (direction_ker hs he hx hd))
      (fun h => normal_not_direction _ _ (h hu))
  have h₀ := Submodule.finrank_lt_finrank_of_lt hlt
  have h₁ := (LinearMap.ker (shape A x).toLinearMap).finrank_le
  rw [hf] at h₀
  rw [finrank_euclideanSpace_fin] at h₁
  have hk : LinearMap.ker (shape A x).toLinearMap = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_euclideanSpace_fin]; omega)
  exact ContinuousLinearMap.ext fun v => show v ∈ LinearMap.ker (shape A x).toLinearMap by simp [hk]

theorem curvature_shape_zero (hk : 0 < k) (he : shape A x = 0) : curvature A k x = 0 := by
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  apply ContinuousLinearMap.ext
  intro v
  change exteriorPower.map k (shape A x).toLinearMap v = 0
  have hv : v ∈ Submodule.span ℝ (Set.range (exteriorPower.ιMulti ℝ k (M := E n))) :=
    by simp [exteriorPower.ιMulti_span]
  induction hv using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add,ha,hb,add_zero]
  | smul c a _ ha => rw [map_smul,ha,smul_zero]
  | mem a ha =>
    obtain ⟨g,rfl⟩ := ha
    rw [exteriorPower.map_apply_ιMulti,he]
    exact AlternatingMap.map_zero _

end Dar.Boundary
