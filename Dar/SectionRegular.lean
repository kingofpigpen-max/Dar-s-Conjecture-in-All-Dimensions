module

public import Dar.SectionFrame

@[expose] public section

/-!
# Normal directions of parallel sections

A section meeting the interior inherits a unique normal at each
boundary point. Indeed, the ambient tangent ball cuts out a ball
of radius equal to its radius times the length of the projected normal.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary.Chart.Frame
open Competitor

variable {n j : ℕ} {F : Frame n j} {K Y : ConvexBody (E n)} {s : ℝ} {t : F.Vᗮ}
  {x : E n} {y : E j} {u : U n} {v : U j}

def Active (F : Frame n j) (K : ConvexBody (E n)) (t : F.Vᗮ) : Prop :=
  (F.slice t (interior (K : Set (E n)))).Nonempty

theorem Active.full (h : F.Active K t) : (interior (K : Set (E n))).Nonempty :=
  ⟨_,h.choose_spec⟩

theorem Active.mem (h : F.Active K t) :
    y ∈ F.body K t ↔ F.point t y ∈ K := by
  change y ∈ (F.body K t : Set (E j)) ↔ _
  obtain ⟨x,hx⟩ := h
  have hm : F.point t x ∈ K := interior_subset hx
  rw [F.body_eq (show (F.slice t (K : Set (E n))).Nonempty from ⟨x,hm⟩)]
  rfl

theorem Active.interior (h : F.Active K t)
    (hy : F.point t y ∈ interior (K : Set (E n))) :
    y ∈ _root_.interior (↑(F.body K t) : Set (E j)) := by
  have hsub : F.point t ⁻¹' _root_.interior (K : Set (E n)) ⊆ (F.body K t : Set (E j)) :=
    fun _ hz => h.mem.mpr (interior_subset hz)
  exact interior_maximal hsub (isOpen_interior.preimage (F.continuous_point t)) hy

theorem Active.body_full (h : F.Active K t) : (_root_.interior (↑(F.body K t) : Set (E j))).Nonempty :=
  ⟨_,h.interior h.choose_spec⟩

theorem Active.frontier (h : F.Active K t) (hy : y ∈ frontier (↑(F.body K t) : Set (E j))) :
    F.point t y ∈ _root_.frontier (K : Set (E n)) :=
  ⟨subset_closure (h.mem.mp ((F.body K t).isClosed.frontier_subset hy)),
    fun h' => hy.2 (h.interior h')⟩

theorem inner_point (F : Frame n j) (t : F.Vᗮ) (x : E n) (y : E j) :
    ⟪x,F.point t y⟫ = ⟪x,t.val⟫ + ⟪F.part x,y⟫ := by
  rw [point,inner_add_right,part_inner]

theorem Active.ne_zero (h : F.Active K t) (hu : (u,F.point t y) ∈ bundle K) :
    F.part u.val ≠ 0 := by
  obtain ⟨z,hz⟩ := h
  have hlt := interior_lt_h (show F.point t z ∈ _root_.interior (K : Set (E n)) from hz) u
  rw [← show ⟪F.point t y,u.val⟫ = Competitor.h K u from hu.2,
    real_inner_comm u.val (F.point t z),real_inner_comm u.val (F.point t y),inner_point,inner_point] at hlt
  intro he
  simp only [he,inner_zero_left,lt_self_iff_false] at hlt

theorem Active.bundle (h : F.Active K t) (hu : (u,F.point t y) ∈ bundle K) :
    (F.direction u,y) ∈ _root_.Dar.Boundary.bundle (F.body K t) := by
  have hy : y ∈ F.body K t := h.mem.mpr hu.1
  refine ⟨hy,le_antisymm ((F.body K t).inner_le_innerSupportFun _ hy)
    (innerSupportFun_le_iff.mpr ?_)⟩
  intro z hz
  have hle := (mem_bundle_iff.mp hu).inner_le (h.mem.mp hz)
  rw [inner_point,inner_point,← F.recover u,
    real_inner_smul_left,real_inner_smul_left] at hle
  change ⟪z,(F.direction u).val⟫ ≤ ⟪y,(F.direction u).val⟫
  rw [real_inner_comm,real_inner_comm _ y]
  exact le_of_mul_le_mul_left (le_of_add_le_add_left hle) (norm_pos_iff.mpr (h.ne_zero hu))

private theorem inside_parallel (hx : x ∈ Y) (hs : 0 < s) {w : E n} (hw : ‖w‖ < 1) :
    x+s • w ∈ interior (↑(Y+s • unitBall n) : Set (E n)) := by
  apply interior_mono (s := x +ᵥ (↑(s • unitBall n) : Set (E n))) (by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨x,hx,z,hz,rfl⟩)
  rw [interior_vadd,coe_smul,interior_smul₀ hs.ne']
  refine ⟨_,⟨w,?_,rfl⟩,rfl⟩
  rw [coe_unitBall]
  apply interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
  simpa [Metric.mem_ball] using hw

theorem active_of_bundle (hs : 0 < s) (he : K = Y+s • unitBall n)
    (hu : (u,F.point t y) ∈ bundle K) (hp : F.part u.val ≠ 0) : F.Active K t := by
  subst K
  obtain ⟨hx,hu'⟩ := parallel_point hs.le hu
  have hw : ‖u.val-F.lift (F.part u.val)‖ < 1 := by
    have h₁ := F.norm_sq (u.val-F.lift (F.part u.val))
    rw [map_sub,part_lift,sub_self,norm_zero,map_sub,index_lift,sub_zero] at h₁
    have h₂ := F.norm_sq u.val
    rw [mem_sphere_zero_iff_norm.mp u.property] at h₂
    nlinarith [norm_pos_iff.mpr hp]
  refine ⟨y-s • F.part u.val,?_⟩
  change F.point t (y-s • F.part u.val) ∈ interior (↑(Y+s • unitBall n) : Set (E n))
  rw [point,map_sub,map_smul,← add_sub_assoc,← point,hx,add_sub_assoc,← smul_sub]
  exact inside_parallel hu'.1 hs hw

private theorem tangent_point (hs : 0 < s) (he : K = Y+s • unitBall n)
    (hu : (u,F.point t y) ∈ bundle K) (v : U j) :
    F.point t (y+s • (‖F.part u.val‖ • v.val-F.part u.val)) ∈ K := by
  subst K
  obtain ⟨hx,hu'⟩ := parallel_point hs.le hu
  let z := ‖F.part u.val‖ • v.val-F.part u.val
  have hw : ‖u.val+F.lift z‖ ≤ 1 := by
    have h₁ := F.norm_sq (u.val+F.lift z)
    rw [map_add,part_lift,show F.part u.val+z = ‖F.part u.val‖ • v.val by
      unfold z; abel,map_add,index_lift,add_zero,norm_smul,
      mem_sphere_zero_iff_norm.mp v.property,Real.norm_of_nonneg (norm_nonneg _),mul_one] at h₁
    have h₂ := F.norm_sq u.val
    rw [mem_sphere_zero_iff_norm.mp u.property] at h₂
    nlinarith
  rw [point_add,map_smul,hx,add_assoc,← smul_add]
  exact ⟨_,hu'.1,_,⟨_,mem_unitBall.mpr hw,rfl⟩,rfl⟩

theorem Active.unique (h : F.Active K t) (hs : 0 < s) (he : K = Y+s • unitBall n)
    (hu : (u,F.point t y) ∈ _root_.Dar.Boundary.bundle K)
    (hv : (v,y) ∈ _root_.Dar.Boundary.bundle (F.body K t)) : v = F.direction u := by
  have hle := (mem_bundle_iff.mp hv).inner_le (h.mem.mpr (tangent_point hs he hu v))
  rw [inner_add_right,real_inner_smul_right,add_le_iff_nonpos_right] at hle
  have h' := nonpos_of_mul_nonpos_right hle hs
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp v.property,one_pow,mul_one,sub_nonpos] at h'
  apply Subtype.ext
  have h₀ := mem_sphere_zero_iff_norm.mp v.property
  have h₁ := mem_sphere_zero_iff_norm.mp (F.direction u).property
  apply (inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) h₀ h₁).mp
  apply le_antisymm
  · simpa only [h₀,h₁,mul_one] using real_inner_le_norm v.val (F.direction u).val
  nth_rw 2 [← F.recover u] at h'
  rw [real_inner_smul_right] at h'
  exact one_le_of_le_mul_left₀ (norm_pos_iff.mpr (h.ne_zero hu)) h'

theorem Active.regular (h : F.Active K t) (hs : 0 < s) (he : K = Y+s • unitBall n) :
    Regular (F.body K t) := by
  intro y v w hv hw
  obtain ⟨d,hd⟩ := K.exists_isOuterNormal h.full (h.frontier (mem_bundle_iff.mp hv).mem_frontier)
  let u : U n := ⟨d,mem_sphere_zero_iff_norm.mpr hd.norm_eq_one⟩
  have hu : (u,F.point t y) ∈ _root_.Dar.Boundary.bundle K := mem_bundle_iff.mpr hd
  exact (h.unique hs he hu hv).trans (h.unique hs he hu hw).symm

end Dar.Boundary.Chart.Frame
