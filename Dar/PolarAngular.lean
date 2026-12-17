module

public import Dar.PolarSector

@[expose] public section

/-!
# The angular part of the Monge–Ampère measure

Every radius of the reverse radial Gauss image occurs in the subgradient
image of the sector. Its length is the product of a support value and a
radial value. Compactness bounds this product away from zero and infinity.
-/

open MeasureTheory Set Metric ConvexBody Convex TauCeti Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Rolling
open Competitor

variable {n : ℕ} {K : ConvexBody (E n)}


private theorem face_outer (v : U n) (p : E n) :
    (p ∈ K ∧ ⟪p,v.val⟫ = K.innerSupportFun v.val) ↔ K.IsOuterNormal p v.val := by
  have hv := mem_sphere_zero_iff_norm.mp v.property
  constructor
  · rintro ⟨hp,he⟩
    apply ConvexBody.isOuterNormal_iff.mpr
    refine ⟨⟨subset_closure hp,?_⟩,hv,?_⟩
    · intro hi
      obtain ⟨r,hr,hm⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
      have hg : p + (r/2) • v.val ∈ K := by
        apply hm
        rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,hv,mul_one,
          Real.norm_of_nonneg (half_pos hr).le]
        exact half_lt_self hr
      have h := K.inner_le_innerSupportFun v.val hg
      rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hv,he] at h
      linarith
    · intro z hz
      rw [real_inner_comm z v.val, real_inner_comm p v.val,he]
      exact K.inner_le_innerSupportFun _ hz
  · intro h
    refine ⟨h.mem,le_antisymm (K.inner_le_innerSupportFun _ h.mem) ?_⟩
    apply innerSupportFun_le_iff.mpr
    intro z hz
    rw [real_inner_comm v.val z,real_inner_comm v.val p]
    exact (ConvexBody.isOuterNormal_iff.mp h).2.2 z hz

private noncomputable def lengthFactor (K : ConvexBody (E n)) (v u : U n) :=
  K.innerSupportFun v.val * radialFun (K : Set (E n)) u.val

private theorem ray_sub (hK : (0 : E n) ∈ interior (K : Set (E n))) {t : ℝ} (ht : 0 < t)
    (v : U n) (y : E n) :
    y ∈ subdifferential (innerₗ (E n)) (fun z => (F K z : EReal)) (t • v.val) ↔
      ∃ u : U n, K.IsOuterNormal (radialBoundaryMap (K : Set (E n)) u) v.val ∧
        y = (t * lengthFactor K v u) • u.val := by
  rw [sub_face hK (smul_ne_zero ht.ne' (ne_zero_of_mem_unit_sphere v)),
    K.innerSupportFun_smul_of_nonneg _ ht.le]
  constructor
  · rintro ⟨p,hp,he,rfl⟩
    rw [real_inner_smul_right] at he
    have h := (face_outer v p).mp ⟨hp,mul_left_cancel₀ ht.ne' he⟩
    have hf := h.mem_frontier
    rw [← range_radialBoundaryMap K.isCompact K.convex hK] at hf
    obtain ⟨u,rfl⟩ := hf
    exact ⟨u,h,by rw [radialBoundaryMap_def,smul_smul,mul_assoc]; rfl⟩
  · rintro ⟨u,h,rfl⟩
    obtain ⟨hp,he⟩ := (face_outer _ _).mpr h
    exact ⟨_,hp,by rw [real_inner_smul_right,he],
      by rw [radialBoundaryMap_def,smul_smul,mul_assoc]; rfl⟩

private theorem angular_inclusions [Nonempty (Fin n)]
    (hK : (0 : E n) ∈ interior (K : Set (E n))) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ s : Set (U n),
      sector (reverseRadialGaussImage K s) a ⊆ faceImage K (sector s 1) ∧
      faceImage K (sector s 1) ⊆ sector (reverseRadialGaussImage K s) b := by
  have hs := isStarBody_of_isCompact_convex K.isCompact K.convex hK
  have hp (v u : U n) : 0 < lengthFactor K v u :=
    mul_pos (support_pos hK v) (hs.radialFun_pos (ne_zero_of_mem_unit_sphere u))
  have hc : Continuous (fun p : U n × U n => lengthFactor K p.1 p.2) :=
    ((continuous_innerSupportFun_sphere K).comp continuous_fst).mul
      (hs.continuous_radialFun.comp continuous_snd)
  obtain ⟨v,hv⟩ := (NormedSpace.sphere_nonempty.mpr zero_le_one : (sphere (0 : E n) 1).Nonempty)
  have hne : (univ : Set (U n × U n)).Nonempty := ⟨(⟨v,hv⟩,⟨v,hv⟩),mem_univ _⟩
  obtain ⟨p,_,ha⟩ := isCompact_univ.exists_isMinOn hne hc.continuousOn
  obtain ⟨q,_,hb⟩ := isCompact_univ.exists_isMaxOn hne hc.continuousOn
  refine ⟨_,_,hp p.1 p.2,hp q.1 q.2,fun s => ⟨?_,?_⟩⟩
  · intro y hy
    rw [sector,Set.mem_smul] at hy
    obtain ⟨t,⟨ht,hta⟩,_,⟨u,hu,rfl⟩,rfl⟩ := hy
    obtain ⟨w,hw,hn⟩ := mem_reverseRadialGaussImage_iff.mp hu
    have ht' := div_pos ht (hp w u)
    have hl : t / lengthFactor K w u < 1 :=
      (div_lt_one (hp w u)).mpr (hta.trans_le (ha (mem_univ (w,u))))
    rw [faceImage,mem_subgradientImage_iff]
    exact ⟨_,Set.mem_smul.mpr ⟨_,⟨ht',hl⟩,_,⟨w,hw,rfl⟩,rfl⟩,
      (ray_sub hK ht' w _).mpr ⟨u,hn,by rw [div_mul_cancel₀ _ (hp w u).ne']⟩⟩
  · intro y hy
    rw [faceImage,mem_subgradientImage_iff] at hy
    obtain ⟨x,hx,hy⟩ := hy
    rw [sector,Set.mem_smul] at hx
    obtain ⟨t,⟨ht,htb⟩,_,⟨w,hw,rfl⟩,rfl⟩ := hx
    obtain ⟨u,hn,rfl⟩ := (ray_sub hK ht w _).mp hy
    rw [sector,Set.mem_smul]
    exact ⟨_,⟨mul_pos ht (hp w u),
      (mul_lt_of_lt_one_left (hp w u) htb).trans_le (hb (mem_univ (w,u)))⟩,
      _,⟨u,mem_reverseRadialGaussImage_iff.mpr ⟨w,hw,hn⟩,rfl⟩,rfl⟩

theorem angular_MA [Nonempty (Fin n)] (hK : (0 : E n) ∈ interior (K : Set (E n))) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ s : Set (U n), IsClosed s →
      ENNReal.ofReal a * (volume : Measure (E n)).toSphere (reverseRadialGaussImage K s) ≤
        (MA K).toSphere s ∧ (MA K).toSphere s ≤
      ENNReal.ofReal b * (volume : Measure (E n)).toSphere (reverseRadialGaussImage K s) := by
  obtain ⟨a,b,ha,hb,h⟩ := angular_inclusions hK
  refine ⟨a^n,b^n,pow_pos ha _,pow_pos hb _,fun s hs => ?_⟩
  have hm := (isClosed_reverseRadialGaussImage K hK hs).measurableSet
  rw [← spherical_sector hm ha,← spherical_sector hm hb,Measure.toSphere_apply' _ hs.measurableSet]
  have he := MA_apply hK (sector_measurable hs.measurableSet)
  unfold sector at he
  rw [he,show Module.finrank ℝ (E n) = n by simp [E]]
  exact ⟨mul_le_mul_right (measure_mono (h s).1) _,mul_le_mul_right (measure_mono (h s).2) _⟩

end Dar.Rolling
