module

public import Dar.Competitor
public import PaperLib.Geometry.Convex.MixedVolume.CauchyProjection
public import PaperLib.Geometry.Convex.MixedVolume.MinkowskiPolytope

@[expose] public section

/-!
# Cutting a convex body by a hyperplane

After adding the same convex body to both parts, their intersection
is the corresponding sum with the common section. Differentiation of
the volume identity gives a valuation of surface area measures. The
section contributes two equal atoms at the opposite unit normals.
-/

open MeasureTheory Set Metric ConvexBody
open scoped Pointwise RealInnerProductSpace

namespace Dar.Cut

open Competitor

variable {n : ℕ} {C A B F : ConvexBody (E n)}

private theorem dim_pos (u : U n) : 1 ≤ n := by
  by_contra h
  have : n = 0 := by omega
  subst n
  have hn := mem_sphere_zero_iff_norm.mp u.property
  simp [Subsingleton.elim u.val 0] at hn

/-- The first variation in a Minkowski direction, including bodies
with empty interior. -/
theorem derivative (hn : 1 ≤ n) (C L : ConvexBody (E n)) :
    HasDerivWithinAt (fun s : ℝ => volume.real (↑(C + max s 0 • L) : Set (E n)))
      (∫ v, h L v ∂areaMeasure (n-1) C) (Ici 0) 0 := by
  have he : mixedQuermassintegral 0 C L =
      mixedVolume (fun i : Fin n => if i.val < n - 1 then C else L) := by
    rw [mixedQuermassintegral_def]
    congr 1
    funext i
    by_cases hi : i.val < n - 1
    · simp [hi, show i.val + 1 < n by omega]
    · simp [hi, show i.val + 1 = n by omega]
  have hv := hasDerivWithinAt_volume_real_add_smul hn C L
  have hm := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure hn le_rfl C L
  rw [Nat.sub_self] at hm
  rw [← he, hm, mul_inv_cancel_left₀ (show (n : ℝ) ≠ 0 by positivity)] at hv
  exact hv

/-- A point in both sums has a decomposition with the first summand
on the cutting plane. Interpolate the two decompositions at that height. -/
theorem inter_add (u : U n) (t : ℝ)
    (ha : (A : Set (E n)) = (C : Set (E n)) ∩ {x | ⟪x,u.val⟫ ≤ t})
    (hb : (B : Set (E n)) = (C : Set (E n)) ∩ {x | t ≤ ⟪x,u.val⟫})
    (hf : (F : Set (E n)) = (C : Set (E n)) ∩ {x | ⟪x,u.val⟫ = t})
    (L : ConvexBody (E n)) :
    (↑(A+L) : Set (E n)) ∩ (↑(B+L) : Set (E n)) = (↑(F+L) : Set (E n)) := by
  rw [coe_add, coe_add, coe_add, ha, hb, hf]
  ext z
  constructor
  · rintro ⟨⟨x,⟨hx,hx'⟩,v,hv,he⟩,y,⟨hy,hy'⟩,w,hw,he'⟩
    change ⟪x,u.val⟫ ≤ t at hx'
    change t ≤ ⟪y,u.val⟫ at hy'
    have ht : t ∈ segment ℝ ⟪x,u.val⟫ ⟪y,u.val⟫ := by
      rw [segment_eq_Icc (hx'.trans hy')]
      exact ⟨hx',hy'⟩
    obtain ⟨a,b,ha,hb,hab,ht⟩ := ht
    refine ⟨a • x + b • y,⟨C.convex hx hy ha hb hab,?_⟩,
      a • v + b • w,L.convex hv hw ha hb hab,?_⟩
    · change ⟪a • x + b • y,u.val⟫ = t
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      exact ht
    · dsimp only at he he' ⊢
      rw [add_add_add_comm, ← smul_add, ← smul_add, he, he', ← add_smul, hab, one_smul]
  · rintro ⟨x,⟨hx,hx'⟩,v,hv,he⟩
    change ⟪x,u.val⟫ = t at hx'
    exact ⟨⟨x,⟨hx,hx'.le⟩,v,hv,he⟩,x,⟨hx,hx'.ge⟩,v,hv,he⟩

/-- Surface area measures of the two closed pieces count the section
in both orientations. This identity requires no choice of origin. -/
theorem valuation (u : U n) (t : ℝ)
    (ha : (A : Set (E n)) = (C : Set (E n)) ∩ {x | ⟪x,u.val⟫ ≤ t})
    (hb : (B : Set (E n)) = (C : Set (E n)) ∩ {x | t ≤ ⟪x,u.val⟫})
    (hf : (F : Set (E n)) = (C : Set (E n)) ∩ {x | ⟪x,u.val⟫ = t}) :
    areaMeasure (n-1) A + areaMeasure (n-1) B =
      areaMeasure (n-1) C + areaMeasure (n-1) F := by
  have hc : (A : Set (E n)) ∪ (B : Set (E n)) = (C : Set (E n)) := by
    rw [ha, hb, ← inter_union_distrib_left]
    exact inter_eq_self_of_subset_left fun x _ => le_total ⟪x,u.val⟫ t
  have hvol (L : ConvexBody (E n)) :
      volume.real (↑(A+L) : Set (E n)) + volume.real (↑(B+L) : Set (E n)) =
      volume.real (↑(C+L) : Set (E n)) + volume.real (↑(F+L) : Set (E n)) := by
    have hu : (↑(A+L) : Set (E n)) ∪ (↑(B+L) : Set (E n)) = (↑(C+L) : Set (E n)) := by
      rw [coe_add, coe_add, coe_add, ← Set.union_add, hc]
    rw [← hu, ← inter_add u t ha hb hf L]
    exact (measureReal_union_add_inter (B+L).isCompact.measurableSet
      (A+L).isCompact.measure_lt_top.ne (B+L).isCompact.measure_lt_top.ne).symm
  have hn := dim_pos u
  apply measure_eq_of_integral_innerSupportFun_eq
  intro L
  have hi (X : ConvexBody (E n)) : Integrable (h L) (areaMeasure (n-1) X) :=
    (Convex.continuous_innerSupportFun_sphere L).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  change (∫ v, h L v ∂(areaMeasure (n-1) A + areaMeasure (n-1) B)) =
    ∫ v, h L v ∂(areaMeasure (n-1) C + areaMeasure (n-1) F)
  rw [integral_add_measure (hi A) (hi B), integral_add_measure (hi C) (hi F)]
  have hd := (derivative hn A L).add (derivative hn B L)
  have hd' := (derivative hn C L).add (derivative hn F L)
  have he := hd'.congr
    (f₁ := fun s => volume.real (↑(A + max s 0 • L) : Set (E n)) +
      volume.real (↑(B + max s 0 • L) : Set (E n)))
    (fun s _ => hvol (max s 0 • L)) (hvol (max (0:ℝ) 0 • L))
  exact (hd.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (he.derivWithin (uniqueDiffWithinAt_Ici 0))

/-- A codimension-one slice has zero ambient volume. -/
theorem plane_null (u : U n) (t : ℝ) :
    volume {x : E n | ⟪x,u.val⟫ = t} = 0 := by
  let P : AffineSubspace ℝ (E n) := {
    carrier := {x : E n | ⟪x,u.val⟫ = t}
    smul_vsub_vadd_mem' := by
      intro a x y z hx hy hz
      simp only [mem_ofPred_eq] at hx hy hz ⊢
      rw [vsub_eq_sub, vadd_eq_add, inner_add_left, real_inner_smul_left,
        inner_sub_left, hx, hy, hz, sub_self, mul_zero, zero_add] }
  refine Measure.addHaar_affineSubspace volume P ?_
  intro hP
  have hp : (t+1) • u.val ∈ P := by rw [hP]; trivial
  change ⟪(t+1) • u.val,u.val⟫ = t at hp
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.property,
    one_pow, mul_one] at hp
  linarith

/-- Segments parallel to the section do not increase its ambient
volume, so their support functions have integral zero. -/
private theorem segment_integral_zero (u : U n) (t : ℝ) (hf : ∀ x ∈ F, ⟪x,u.val⟫ = t)
    (v : E n) (hv : ⟪v,u.val⟫ = 0) :
    (∫ w : U n, |⟪v,w.val⟫| ∂areaMeasure (n-1) F) = 0 := by
  have hzero (s : ℝ) : volume.real (↑(F + max s 0 • symmSegment v) : Set (E n)) = 0 := by
    have hs : (↑(F + max s 0 • symmSegment v) : Set (E n)) ⊆ {x | ⟪x,u.val⟫ = t} := by
      rw [coe_add, coe_smul, coe_symmSegment]
      rintro _ ⟨x,hx,_,⟨_,⟨c,_,rfl⟩,rfl⟩,rfl⟩
      simp [inner_add_left, real_inner_smul_left, hv, hf x hx]
    rw [Measure.real, measure_mono_null hs (plane_null u t), ENNReal.toReal_zero]
  have hd := derivative (dim_pos u) F (symmSegment v)
  simp only [h, innerSupportFun_symmSegment, hzero] at hd
  simpa using (hd.derivWithin (uniqueDiffWithinAt_Ici 0)).symm

/-- A flat section has only the two possible oriented normals. -/
theorem flat_support (u : U n) (t : ℝ) (hf : ∀ x ∈ F, ⟪x,u.val⟫ = t) :
    (areaMeasure (n-1) F).support ⊆ {u,-u} := by
  intro w hw
  have hu := mem_sphere_zero_iff_norm.mp u.property
  have hw' := mem_sphere_zero_iff_norm.mp w.property
  let c := ⟪w.val,u.val⟫
  let v := w.val - c • u.val
  have hv : ⟪v,u.val⟫ = 0 := by
    simp [v, c, inner_sub_left, real_inner_smul_left, hu]
  have hcont : Continuous (fun z : U n => |⟪v,z.val⟫|) :=
    (continuous_const.inner continuous_subtype_val).abs
  have hi : Integrable (fun z : U n => |⟪v,z.val⟫|) (areaMeasure (n-1) F) :=
    hcont.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hi).mp
    (segment_integral_zero u t hf v hv)
  have hvw : |⟪v,w.val⟫| = 0 :=
    Measure.support_subset_of_isClosed (isClosed_eq hcont continuous_const) hae hw
  have hproj : w.val = c • u.val := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    change ⟪v,w.val - c • u.val⟫ = 0
    rw [inner_sub_right, real_inner_smul_right, abs_eq_zero.mp hvw, hv, mul_zero, sub_zero]
  rw [hproj, norm_smul, Real.norm_eq_abs, hu, mul_one] at hw'
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hw' with h | h
  · rw [h,one_smul] at hproj
    exact Or.inl (Subtype.ext hproj)
  · rw [h,neg_one_smul] at hproj
    exact Or.inr (show w = -u from Subtype.ext hproj)

/-- The balance identity implies equality of the two atomic masses. -/
theorem flat_area (u : U n) (t : ℝ) (hf : ∀ x ∈ F, ⟪x,u.val⟫ = t) :
    (areaMeasure (n-1) F).support ⊆ {u,-u} ∧
      areaMeasure (n-1) F {u} = areaMeasure (n-1) F {-u} := by
  have hs := flat_support u t hf
  refine ⟨hs,?_⟩
  let σ := areaMeasure (n-1) F
  let f (v : U n) := ({v} : Set (U n)).indicator (fun _ => (1 : ℝ))
  have hi (v : U n) : Integrable (f v) σ :=
    (integrable_const _).indicator (measurableSet_singleton _)
  have hi' (v : U n) : (∫ w, f v w ∂σ) = σ.real {v} :=
    integral_indicator_one (measurableSet_singleton _)
  have hnorm := mem_sphere_zero_iff_norm.mp u.property
  have hne : -u ≠ u := by
    intro he
    have hu : -u.val = u.val := congrArg Subtype.val he
    have bad := congrArg (fun w : E n => ⟪w,u.val⟫) hu
    norm_num [inner_neg_left, hnorm] at bad
  have he : (fun w : U n => ⟪u.val,w.val⟫) =ᵐ[σ] (fun w => f u w - f (-u) w) := by
    filter_upwards [Measure.support_mem_ae (μ := σ)] with w hw
    rcases hs hw with rfl | hw'
    · simp [f,hne.symm,hnorm]
    · obtain rfl : w = -u := hw'
      simp [f,hne,inner_neg_right,hnorm]
  have ht := integral_congr_ae he
  rw [integral_sub (hi _) (hi _), hi', hi'] at ht
  have hz : (∫ w : U n, ⟪u.val,w.val⟫ ∂σ) = 0 :=
    integral_inner_areaMeasure_eq_zero _ _ _
  rw [hz] at ht
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top σ _) (measure_ne_top σ _)).mp
    (sub_eq_zero.mp ht.symm)

/-- One of the two equal masses is the volume of the projection
of the section onto the linear hyperplane perpendicular to the normal. -/
theorem flat_mass (u : U n) (t : ℝ) (hf : ∀ x ∈ F, ⟪x,u.val⟫ = t) :
    (areaMeasure (n-1) F).real {u} =
      F.projVol (orthHyperplaneProj (mem_sphere_zero_iff_norm.mp u.property)) := by
  let σ := areaMeasure (n-1) F
  have hnorm := mem_sphere_zero_iff_norm.mp u.property
  have hne : -u ≠ u := by
    intro he
    have bad := congrArg (fun w : U n => ⟪w.val,u.val⟫) he
    norm_num [inner_neg_left, hnorm] at bad
  have hproj {s : ℝ} (hs : 0 ≤ s) := volume_real_add_smul_symmSegment F hnorm
    (orthHyperplaneProj_apply_self hnorm) hs
  have hn := dim_pos u
  have hd := derivative hn F (symmSegment u.val)
  have he (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) :
      volume.real (↑(F + max s 0 • symmSegment u.val) : Set (E n)) =
      volume.real (F : Set (E n)) + (2 * F.projVol (orthHyperplaneProj hnorm)) * s := by
    rw [max_eq_left (show 0 ≤ s from hs),hproj hs]
    ring
  have hd' : HasDerivWithinAt (fun s : ℝ => volume.real (F : Set (E n)) +
      (2 * F.projVol (orthHyperplaneProj hnorm)) * s)
      (2 * F.projVol (orthHyperplaneProj hnorm)) (Ici 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul
      (2 * F.projVol (orthHyperplaneProj hnorm))).const_add
        (volume.real (F : Set (E n))) |>.hasDerivWithinAt
  have hi := (hd.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    ((hd'.congr he (he 0 le_rfl)).derivWithin (uniqueDiffWithinAt_Ici 0))
  simp only [h, innerSupportFun_symmSegment] at hi
  have hlin := integral_inner_areaMeasure_eq_zero (n-1) F u.val
  have hcont : Continuous (fun w : U n => ⟪u.val,w.val⟫) :=
    continuous_const.inner continuous_subtype_val
  have hint : Integrable (fun w : U n => ⟪u.val,w.val⟫) σ :=
    hcont.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hid : (fun w : U n => |⟪u.val,w.val⟫| + ⟪u.val,w.val⟫) =ᵐ[σ]
      (fun w => 2 * ({u} : Set (U n)).indicator (fun _ => (1 : ℝ)) w) := by
    filter_upwards [Measure.support_mem_ae (μ := σ)] with w hw
    rcases flat_support u t hf hw with rfl | hw'
    · norm_num [hnorm]
    · obtain rfl : w = -u := hw'
      norm_num [hne,inner_neg_right,hnorm]
  have heq := integral_congr_ae hid
  have hi' : (∫ w, ({u} : Set (U n)).indicator (fun _ => (1:ℝ)) w ∂σ) = σ.real {u} :=
    integral_indicator_one (measurableSet_singleton u)
  rw [integral_add hint.abs hint, integral_const_mul, hi'] at heq
  unfold σ at heq
  rw [hi,hlin,add_zero] at heq
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) heq.symm

/-- A section meeting the interior has positive mass on either side.
Thickening it by the normal segment gives a body with nonempty interior. -/
theorem flat_mass_pos (u : U n) (t : ℝ)
    (hf : (F : Set (E n)) = (C : Set (E n)) ∩ {x | ⟪x,u.val⟫ = t})
    (hi : ∃ x ∈ interior (C : Set (E n)), ⟪x,u.val⟫ = t) :
    0 < (areaMeasure (n-1) F).real {u} := by
  obtain ⟨x,hx,he⟩ := hi
  have hnorm := mem_sphere_zero_iff_norm.mp u.property
  let s (y : E n) := ⟪y,u.val⟫ - t
  let g (y : E n) := y - s y • u.val
  have hs : Continuous s := (continuous_id.inner continuous_const).sub continuous_const
  have hg : Continuous g := continuous_id.sub (hs.smul continuous_const)
  have hsx : s x = 0 := sub_eq_zero.mpr he
  have hgx : g x ∈ interior (C : Set (E n)) := by simpa [g, hsx] using hx
  have hi' : x ∈ interior (↑(F + symmSegment u.val) : Set (E n)) := by
    rw [coe_add, mem_interior_iff_mem_nhds]
    have h₁ := hg.continuousAt (mem_interior_iff_mem_nhds.mp hgx)
    have h₂ := hs.continuousAt (isOpen_Ioo.mem_nhds
      (show s x ∈ Ioo (-1:ℝ) 1 by simp [hsx]))
    filter_upwards [h₁,h₂] with y hy hy'
    refine ⟨g y,?_,s y • u.val,mem_symmSegment.mpr ⟨s y,Ioo_subset_Icc_self hy',rfl⟩,
      sub_add_cancel y _⟩
    rw [hf]
    refine ⟨hy,?_⟩
    change ⟪y - s y • u.val,u.val⟫ = t
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hnorm,one_pow,mul_one]
    exact sub_sub_cancel _ _
  have hp : 0 < volume.real (↑(F + symmSegment u.val) : Set (E n)) :=
    ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume ⟨x,hi'⟩).ne'
      (F + symmSegment u.val).isCompact.measure_lt_top.ne
  have hvol := volume_real_add_smul_symmSegment F hnorm
    (orthHyperplaneProj_apply_self hnorm) (show (0:ℝ) ≤ 1 by norm_num)
  have hz : volume.real (F : Set (E n)) = 0 := by
    rw [Measure.real, measure_mono_null (hf.subset.trans inter_subset_right)
      (plane_null u t), ENNReal.toReal_zero]
  rw [one_smul, hz, zero_add, mul_one] at hvol
  rw [flat_mass u t (fun _ hx => (hf.subset hx).2)]
  rw [hvol] at hp
  linarith

end Dar.Cut
