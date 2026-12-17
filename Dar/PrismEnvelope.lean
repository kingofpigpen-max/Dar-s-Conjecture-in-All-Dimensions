module

public import Dar.Prism
public import Dar.DivisionVolume
import PaperLib.Geometry.Convex.Homothetic

@[expose] public section

/-!
# Retaining just the contact halfspaces

The intersection of the supporting halfspaces at the first contact
normals can be unbounded. Nevertheless its intersection with any
translate of the second body has volume at most one. The proof uses
a bounded Wulff enlargement chosen separately for each translate.
-/

open MeasureTheory Set Convex Filter
open scoped Pointwise RealInnerProductSpace Topology

namespace Dar.Prism
open Competitor Division

variable {n j : ℕ} {K L C : ConvexBody (E n)} {μ ν : Measure (U n)} {u : U n}

/-- Intersection of the supporting halfspaces indexed by the measure's support. -/
def envelope (K : ConvexBody (E n)) (μ : Measure (U n)) : Set (E n) :=
  {x | ∀ v ∈ μ.support, ⟪x, v.1⟫ ≤ h K v}

theorem subset_envelope (K : ConvexBody (E n)) (μ : Measure (U n)) :
    (K : Set (E n)) ⊆ envelope K μ :=
  fun _ hx _ _ => ConvexBody.inner_le_innerSupportFun _ hx

theorem closed_envelope (K : ConvexBody (E n)) (μ : Measure (U n)) :
    IsClosed (envelope K μ) := by
  unfold envelope
  simp only [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (continuous_id.inner continuous_const) continuous_const

theorem convex_envelope (K : ConvexBody (E n)) (μ : Measure (U n)) :
    Convex ℝ (envelope K μ) := by
  intro x hx y hy a b ha hb hab v hv
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx v hv) ha)
    (mul_le_mul_of_nonneg_left (hy v hv) hb)).trans_eq (by rw [← add_mul, hab, one_mul])

/-- The retained halfspaces suffice to bound every translated intersection. -/
theorem envelope_overlap_le (hn : 0 < n) (hc : Contacts K L C μ ν) (z : E n) :
    volume.real (envelope K μ ∩ (z +ᵥ (L : Set (E n)))) ≤ 1 := by
  have := hc.finite
  have := hc.symm.finite
  rcases (envelope K μ ∩ (z +ᵥ (L : Set (E n)))).eq_empty_or_nonempty with he | hne
  · rw [he, measureReal_empty]
    exact zero_le_one
  let Z : ConvexBody (E n) :=
    ⟨_, (convex_envelope K μ).inter (L.convex.vadd z),
      (L.isCompact.vadd z).inter_left (closed_envelope K μ), hne⟩
  let f : U n → ℝ := fun v => max 0 (h Z v - h K v)
  have hf : Continuous f := continuous_const.max
    ((continuous_innerSupportFun_sphere Z).sub (continuous_innerSupportFun_sphere K))
  have hzero (v : U n) (hv : v ∈ μ.support) : f v = 0 :=
    max_eq_left (sub_nonpos.mpr (ConvexBody.innerSupportFun_le_iff.mpr fun _ hx =>
      (show _ ∈ (Z : Set (E n)) from hx).1 v hv))
  have hμ : (∫ v, f v ∂μ) = 0 := by
    have hzero' : f =ᵐ[μ] (fun _ => (0 : ℝ)) := by
      filter_upwards [Measure.support_mem_ae (μ := μ)] with v hv
      exact hzero v hv
    rw [integral_congr_ae hzero', integral_zero]
  have he : (Z : Set (E n)) = perturb K f 1 ∩ (z +ᵥ (L : Set (E n))) := by
    apply Subset.antisymm
    · intro x hx
      refine ⟨mem_wulffShape_iff.mpr ?_, hx.2⟩
      intro v
      rw [one_mul]
      exact (ConvexBody.inner_le_innerSupportFun _ hx).trans
        (by unfold f h; linarith only [le_max_right 0 (Z.innerSupportFun v.1 - K.innerSupportFun v.1)])
    · rintro x ⟨hx, hL⟩
      refine ⟨fun v hv => ?_, hL⟩
      have ht : ⟪x, v.1⟫ ≤ h K v + 1 * f v := (mem_wulffShape_iff.mp hx) v
      simpa only [hzero v hv, mul_zero, add_zero] using ht
  change volume.real (Z : Set (E n)) ≤ 1
  simpa only [hμ, zero_div, mul_zero, add_zero, one_pow] using overlap_majorant hn hc hf he

theorem envelope_inter (hn : 0 < n) (hc : Contacts K L C μ ν)
    (hi : (C : Set (E n)) = (K : Set (E n)) ∩ (L : Set (E n))) :
    envelope K μ ∩ (L : Set (E n)) = (C : Set (E n)) := by
  have hv := envelope_overlap_le hn hc 0
  rw [zero_vadd] at hv
  symm
  refine PaperLib.Convex.eq_of_subset_of_volume_real_le C.isClosed
    ((convex_envelope K μ).inter L.convex) ⟨0, hc.inside⟩ ?_
    (L.isCompact.isBounded.subset inter_subset_right) (hv.trans_eq hc.unit.symm)
  rw [hi]
  exact inter_subset_inter (subset_envelope _ _) Subset.rfl

/-- Strictness of every retained halfspace at a point is uniform by
compactness of the support of the spherical measure. -/
theorem interior_envelope {x : E n} (hx : ∀ v ∈ μ.support, ⟪x, v.1⟫ < h K v) :
    x ∈ interior (envelope K μ) := by
  let S : Set (E n × U n) := {p | ⟪p.1,p.2.1⟫ < h K p.2}
  have hopen : IsOpen S := isOpen_lt
    (continuous_fst.inner (continuous_subtype_val.comp continuous_snd))
    ((continuous_innerSupportFun_sphere K).comp continuous_snd)
  have hsub : ({x} : Set (E n)) ×ˢ μ.support ⊆ S := by
    rintro ⟨y,v⟩ ⟨hy,hv⟩
    obtain rfl : y = x := hy
    exact hx v hv
  obtain ⟨A,B,hA,_,ha,hb,hab⟩ := generalized_tube_lemma isCompact_singleton
    Measure.isClosed_support.isCompact hopen hsub
  refine interior_maximal ?_ hA (ha (mem_singleton _))
  intro y hy v hv
  exact le_of_lt (show ⟪y,v.1⟫ < h K v from hab (show (y,v) ∈ A ×ˢ B from ⟨hy,hb hv⟩))

/-- The exposed face in direction u meets a supporting hyperplane from
the first measure. -/
def FaceContact (C K : ConvexBody (E n)) (μ : Measure (U n)) (u : U n) : Prop :=
  ∃ x ∈ C, ⟪x, u.1⟫ = h C u ∧ ∃ v ∈ μ.support, ⟪x, v.1⟫ = h K v

/-- If an exposed face misses all the retained planes, a positive-height
closed cap of L lies entirely in the interior of the envelope. -/
theorem cap_interior (hn : 0 < n) (hc : Contacts K L C μ ν)
    (hi : (C : Set (E n)) = (K : Set (E n)) ∩ (L : Set (E n)))
    (hfail : ¬FaceContact C K μ u) :
    ∃ c : ℝ, 0 < c ∧ c < h C u ∧
      (L : Set (E n)) ∩ {x | c ≤ ⟪x,u.1⟫} ⊆ interior (envelope K μ) := by
  let A := envelope K μ
  have ha : IsClosed A := closed_envelope _ _
  have he : A ∩ (L : Set (E n)) = (C : Set (E n)) := envelope_inter hn hc hi
  have hpos : 0 < h C u :=
    (ConvexBody.innerSupportFun_pos_iff hc.inside).mpr (ne_zero_of_mem_unit_sphere u)
  let B := (C : Set (E n)) ∩ (interior A)ᶜ
  have hB : IsCompact B := C.isCompact.inter_right isOpen_interior.isClosed_compl
  have hlt (x : E n) (hx : x ∈ B) : ⟪x,u.1⟫ < h C u := by
    refine lt_of_le_of_ne (ConvexBody.inner_le_innerSupportFun _ hx.1) ?_
    intro hx'
    apply hx.2
    apply interior_envelope
    intro v hv
    exact lt_of_le_of_ne ((he.symm.subset hx.1).1 v hv)
      (fun hlast => hfail ⟨x,hx.1,hx',v,hv,hlast⟩)
  obtain ⟨c, hc₀, hc₁, hbelow⟩ :
      ∃ c : ℝ, 0 < c ∧ c < h C u ∧ ∀ x ∈ B, ⟪x,u.1⟫ < c := by
    rcases B.eq_empty_or_nonempty with hem | hne
    · obtain ⟨c,hc₀,hc₁⟩ := exists_between hpos
      exact ⟨c,hc₀,hc₁,by simp [hem]⟩
    obtain ⟨x,hx,hm⟩ := hB.exists_isMaxOn hne
      (show ContinuousOn (fun x => ⟪x,u.1⟫) B from (continuous_id.inner continuous_const).continuousOn)
    obtain ⟨c,hg,hc₁⟩ := exists_between (max_lt hpos (hlt x hx))
    exact ⟨c, (max_lt_iff.mp hg).1, hc₁, fun _ hy => lt_of_le_of_lt (hm hy) (max_lt_iff.mp hg).2⟩
  let T := (L : Set (E n)) ∩ {x | c ≤ ⟪x,u.1⟫}
  have hconn : IsPreconnected T := by
    have hh : Convex ℝ {x | c ≤ ⟪x,u.1⟫} := by
      intro x hx y hy a b ha hb hab
      change c ≤ ⟪a • x + b • y,u.1⟫
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      exact le_trans (show c ≤ a*c + b*c by rw [← add_mul, hab, one_mul])
        (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb))
    exact (L.convex.inter hh).isPreconnected
  have hgood {x : E n} (hx : x ∈ T) (hx' : x ∈ A) : x ∈ interior A := by
    by_contra hbad
    exact (hbelow x ⟨he.subset ⟨hx', hx.1⟩, hbad⟩).not_ge hx.2
  obtain ⟨x,hx,hx'⟩ := C.exists_mem_inner_eq_innerSupportFun u.1
  have hxT : x ∈ T := ⟨(he.symm.subset hx).2, hc₁.le.trans_eq hx'.symm⟩
  refine ⟨c, hc₀, hc₁, ?_⟩
  intro y hy
  by_contra hy'
  have hcover : T ⊆ interior A ∪ Aᶜ := by
    intro p hp
    exact or_iff_not_imp_right.mpr fun hk => hgood hp (not_not.mp hk)
  obtain ⟨z, _, hz, hz'⟩ := hconn _ _ isOpen_interior ha.isOpen_compl hcover
    ⟨x, hxT, hgood hxT (he.symm.subset hx).1⟩ ⟨y, hy, fun h => hy' (hgood hy h)⟩
  exact hz' (interior_subset hz)

end Dar.Prism
