module

public import Dar.GraphSlope

@[expose] public section

/-!
# Regularity of section profiles with a rolling ball

The Gauss map of the ambient body is Lipschitz. Its oblique
projection gives a locally Lipschitz gradient in every active section.
-/

open Set ConvexBody Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise NNReal
namespace Dar.Boundary.Chart
open Competitor

variable {j n : ℕ} {e v : U j} {P : ConvexBody (E j)} {y : E j}

theorem roofAt_lip (hp : 0 < ⟪v.val,e.val⟫) (hi : 0 ∈ interior (shadow e P y)) :
    ∃ M : ℝ≥0, ∃ S ∈ 𝓝 (0:base e), LipschitzOnWith M (roofAt e P y) S := by
  obtain ⟨C,S,hS,hl⟩ := (height_convex P y hp).locallyLipschitzOn_interior hi
  rw [nhdsWithin_eq_nhds.mpr (isOpen_interior.mem_nhds hi)] at hS
  let W := (ContinuousLinearMap.id ℝ ℝ).smulRight e.val
  have h := ((incline e v).lipschitzWith.lipschitzOnWith.sub (W.lipschitzWith.comp_lipschitzOnWith hl))
  refine ⟨‖incline e v‖₊ + ‖W‖₊*C,S ∩ shadow e P y,inter_mem hS (mem_interior_iff_mem_nhds.mp hi),?_⟩
  apply LipschitzOnWith.of_dist_le_mul (K := ‖incline e v‖₊ + ‖W‖₊*C)
  intro x hx z hz
  have he := h.dist_le_mul x hx.1 z hz.1
  change dist (incline e v x - height e v P y x • e.val) (incline e v z - height e v P y z • e.val) ≤ _ at he
  rw [← graph_displacement hp hx.2,← graph_displacement hp hz.2,dist_sub_right] at he
  exact he

namespace Frame

variable {F : Frame n j} {u : U n} {K Y : ConvexBody (E n)} {s : ℝ} {t : F.Vᗮ}

theorem shadow_inside (hs : 0 < s) (he : K = Y+s • unitBall n)
    (hu : (u,F.point t y) ∈ bundle K) (hp : 0 < ⟪u.val,F.axis.val⟫) :
    0 ∈ interior (shadow F.vertical (F.body K t) y) := by
  subst K
  obtain ⟨hx,hb⟩ := parallel_point hs.le hu
  let a := ⟪u.val,F.axis.val⟫
  have hw : ‖u.val-a • F.axis.val‖ < 1 := by
    have hn := norm_sub_sq_real u.val (a • F.axis.val)
    rw [mem_sphere_zero_iff_norm.mp u.property,norm_smul,Real.norm_of_nonneg hp.le,
      mem_sphere_zero_iff_norm.mp F.axis.property,real_inner_smul_right] at hn
    unfold a at *
    nlinarith [norm_nonneg (u.val-⟪u.val,F.axis.val⟫ • F.axis.val)]
  let z := y-(s*a) • F.vertical.val
  have hz : F.point t z ∈ interior (↑(Y+s • unitBall n) : Set (E n)) := by
    have hq : F.point t z = nearest Y (F.point t y)+s • (u.val-a • F.axis.val) := by
      change F.point t (y-(s*a) • F.vertical.val) = _
      conv_lhs => rw [point,map_sub,map_smul,← add_sub_assoc,← point,hx]
      rw [smul_sub,smul_smul,← add_sub_assoc]
      rfl
    rw [hq]
    apply interior_mono (s := nearest Y (F.point t y) +ᵥ (↑(s • unitBall n) : Set (E n))) (by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,hb.1,x,hx,rfl⟩)
    rw [interior_vadd,coe_smul,interior_smul₀ hs.ne']
    refine ⟨_,⟨_,?_,rfl⟩,rfl⟩
    rw [coe_unitBall]
    apply interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
    simpa [Metric.mem_ball] using hw
  have ha := active_of_bundle hs rfl hu (F.direction_pos hp).1
  have h₀ : project F.vertical z = project F.vertical y := by
    rw [show z = y+(-(s*a)) • F.vertical.val by rw [neg_smul]; rfl,project_add]
  rw [mem_interior_iff_mem_nhds]
  have hc : ContinuousAt (fun x : base F.vertical => x.val+z) 0 := by fun_prop
  have hm : ∀ᶠ x : base F.vertical in 𝓝 0, x.val+z ∈ F.body (Y+s • unitBall n) t :=
    hc.eventually (by
      simp only [Submodule.coe_zero,zero_add]
      exact mem_interior_iff_mem_nhds.mp (ha.interior hz))
  filter_upwards [hm] with x h
  exact ⟨_,h,by rw [map_add,h₀,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]⟩

variable [NeZero j]

theorem normal_zero (hs : 0 < s) (he : K = Y+s • unitBall n)
    (hu : (u,F.point t y) ∈ bundle K) (hp : 0 < ⟪u.val,F.axis.val⟫) :
    normal (F.body K t) (roofAt F.vertical (F.body K t) y 0) = F.direction u := by
  have ha := active_of_bundle hs he hu (F.direction_pos hp).1
  rw [roofAt_zero (ha.bundle hu) (F.direction_pos hp).2]
  exact (ha.regular hs he).normal_eq ha.body_full (ha.bundle hu)

theorem tilt_lip (hs : 0 < s) (he : K = Y+s • unitBall n)
    (hu : (u,F.point t y) ∈ bundle K) (hp : 0 < ⟪u.val,F.axis.val⟫) :
    ∃ M : ℝ≥0, ∃ S ∈ 𝓝 (0:base F.vertical), LipschitzOnWith M
      (tilt F.vertical (F.direction u) (F.body K t) y) S := by
  subst K
  have ha := active_of_bundle hs rfl hu (F.direction_pos hp).1
  have hi := shadow_inside hs rfl hu hp
  obtain ⟨C,S,hS,hc⟩ := roofAt_lip (F.direction_pos hp).2 hi
  let Q := rollingNormal Y s ∘ F.point t ∘ roofAt F.vertical (F.body (Y+s • unitBall n) t) y
  have hl := ((rollingNormal_lipschitz Y s).comp (F.isometry_point t).lipschitzWith).comp_lipschitzOnWith hc
  obtain ⟨B,U,hU,hb⟩ := (aslope_contDiffAt hp).exists_lipschitzOnWith
  have hq : Q 0 = u.val := by
    simp only [Q,Function.comp_apply,roofAt_zero (ha.bundle hu) (F.direction_pos hp).2,
      rollingNormal_eq hs hu]
  have hq' : ContinuousAt Q 0 := hl.continuousOn.continuousAt hS
  have hpre : Q ⁻¹' U ∈ 𝓝 0 := hq'.preimage_mem_nhds (hq.symm ▸ hU)
  let D := (S ∩ Q ⁻¹' U) ∩ shadow F.vertical (F.body (Y+s • unitBall n) t) y
  have h₁ := hb.comp (hl.mono (show D ⊆ S from fun _ h => h.1.1)) (fun _ h => h.1.2)
  have hem (x) (hx : x ∈ D) :
      slope F.vertical (normal _ (roofAt F.vertical (F.body (Y+s • unitBall n) t) y x)) =
        F.aslope (Q x) :=
    ha.slope_eq hs rfl (roofAt_frontier hx.2) (rollingNormal Y s) (fun _ h => rollingNormal_eq hs h)
  refine ⟨B * (‖s⁻¹‖₊ * 1 * C),D,inter_mem (inter_mem hS hpre) (mem_interior_iff_mem_nhds.mp hi),?_⟩
  intro x hx z hz
  unfold tilt
  rw [edist_sub_right]
  exact le_trans (le_of_eq (congrArg₂ edist (hem x hx) (hem z hz))) (h₁ hx hz)

end Frame
end Dar.Boundary.Chart
