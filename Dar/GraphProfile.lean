module

public import Dar.GraphSmooth

@[expose] public section

/-!
# The transverse Hessian in graph coordinates

The same change of coordinates applies to every regular member of
the family at the prescribed normal. Only the shape operator varies.
-/

open Set ConvexBody Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal
namespace Dar.Boundary.Chart.Frame
open Competitor

variable {n j : ℕ} [NeZero j] {F : Frame n j} {K L Y : ConvexBody (E n)}
  {u : U n} {t : F.Vᗮ} {s : ℝ} {y : E j} {x : ℝ × F.Vᗮ}

set_option maxHeartbeats 500000 in
theorem tilt_deriv (hs : 0 < s) (he : K = Y+s • unitBall n)
    (hu : (u,F.point t y) ∈ bundle K) (hp : 0 < ⟪u.val,F.axis.val⟫)
    (hd : DifferentiableAt ℝ (gauss Y) (F.point t y)) :
    HasFDerivAt (tilt F.vertical (F.direction u) (F.body K t) y)
      (congruence F.vertical (F.direction u) (F.sectionShape u (shape Y (F.point t y)))) 0 := by
  subst K
  have ha := active_of_bundle hs rfl hu (F.direction_pos hp).1
  have hi := shadow_inside hs rfl hu hp
  have hn := normal_zero hs rfl hu hp
  have hv := (F.direction_pos hp).2
  let D := roofAt F.vertical (F.body (Y+s • unitBall n) t) y
  have hz : D 0 = y := roofAt_zero (ha.bundle hu) hv
  have hr := roofAt_deriv ha.body_full (ha.regular hs rfl) hv hi (by rw [hn]; exact hv)
  rw [hn] at hr
  let P := F.point t ∘ D
  have hP : HasFDerivAt P ((F.tangentLift u).comp (incline F.vertical (F.direction u))) 0 := by
    have h := (F.lift.toContinuousLinearMap.hasFDerivAt.comp 0 hr).const_add t.val
    have he : (F.tangentLift u).comp (incline F.vertical (F.direction u)) =
        F.lift.toContinuousLinearMap.comp (incline F.vertical (F.direction u)) := by
      apply ContinuousLinearMap.ext
      exact incline_lift hp
    rw [he]
    exact h
  have h₀ : P 0 = F.point t y := by simp only [P,Function.comp_apply,hz]
  have hg : HasFDerivAt (gauss Y) (shape Y (F.point t y)) (P 0) := by
    rw [h₀]; exact hd.hasFDerivAt
  have hq : gauss Y (P 0) = u.val := by rw [h₀,gauss_eq hs hu]
  have h := aslope_deriv hp
  have h' := (show HasFDerivAt F.aslope _ ((gauss Y ∘ P) 0) from
    (by rw [Function.comp_apply,hq]; exact h))
  have ht := (h'.comp 0 (hg.comp 0 hP)).sub_const (slope F.vertical (F.direction u))
  rw [aslope_deriv_congr hp] at ht
  apply ht.congr_of_eventuallyEq
  filter_upwards [mem_interior_iff_mem_nhds.mp hi] with z hz'
  exact congrArg (· - slope F.vertical (F.direction u))
    (ha.slope_eq hs rfl (roofAt_frontier hz') (gauss Y) (fun _ h => gauss_eq hs h))

theorem deriv_sectionTilt (hi : InjOn F.index (exposed (K+L) u)) (hp : 0 < ⟪u.val,F.axis.val⟫)
    (hx : x ∈ F.domain K L u) (hd : F.Differentiated K L u x) :
    HasFDerivAt (F.sectionTilt K L u x)
      (congruence F.vertical (F.direction u) (F.sample K L u x)) 0 := by
  obtain ⟨Y,s,hs,he,hg,hW⟩ := operator_spec hd
  rw [sample,hW,← point_contact hi hx]
  apply tilt_deriv hs he (point_exposed hi hx) hp
  rw [point_contact hi hx]
  exact hg.2

theorem profile (hi : InjOn F.index (exposed (K+L) u)) (hp : 0 < ⟪u.val,F.axis.val⟫)
    (hx : x ∈ F.domain K L u) (hd : F.Differentiated K L u x) :
    Sections.Profile (F.sectionBase K L u x) (F.sectionHeight K L u x)
      (F.sectionTilt K L u x) := by
  obtain ⟨Y,s,hs,he,_⟩ := operator_spec hd
  have hu := point_exposed hi hx
  have ha := active_of_bundle hs he hu (F.direction_pos hp).1
  have hn := normal_zero hs he hu hp
  have hv := (F.direction_pos hp).2
  have h₀ := shadow_inside hs he hu hp
  refine ⟨shadow_compact _ _ _,height_convex _ _ hv,height_lower _ _ hv,?_,?_,
    fun _ hn hz => height_strict hv (ha.singleton hu (inj_blend hi (mem_domain.mp hx).1)) hn hz,
    ?_,(deriv_sectionTilt hi hp hx hd).differentiableAt⟩
  · rw [sectionHeight,height,zero_add,sectionAt,roof_eq (ha.bundle hu) hv,
      sub_self,inner_zero_right,zero_div]
  · exact sub_eq_zero.mpr (congrArg (slope F.vertical) hn)
  obtain ⟨C,S,hS,hl⟩ := tilt_lip hs he hu hp
  have hg := roofAt_steep ha.body_full (ha.regular hs he) hv h₀
    (δ := 0) (by rw [hn]; exact hv)
  have hr := hg.and (eventually_mem_set.mpr (isOpen_interior.mem_nhds h₀))
  obtain ⟨r,hr',hb⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hS hr)
  exact ⟨r,hr',fun z hz => (hb hz).2.1.1,
    fun z hz => height_grad ha.body_full (ha.regular hs he) hv (hb hz).2.2 (hb hz).2.1.2,
    C,hl.mono fun _ hz => (hb hz).1⟩

end Dar.Boundary.Chart.Frame
