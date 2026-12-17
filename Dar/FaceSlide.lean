module

public import Dar.FaceVolume

@[expose] public section

/-!
# Supporting displacements of a compact set outside a convex body

The image is a union over all supporting points of an arbitrary
summand. Smooth approximation and outer regularity give the lower
volume bound without any regularity assumption on the summand.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary.Face
open Competitor SmoothSummand

variable {n : ℕ} [NeZero n] {Y B : ConvexBody (E n)} {t : ℝ} {S : Set (E n)}

def slide (Y B : ConvexBody (E n)) (t : ℝ) (S : Set (E n)) : Set (E n) :=
  {z | ∃ x ∈ S, ∃ y, (gaussDirection Y x,y) ∈ bundle B ∧ x+t • y = z}

theorem continuousOn_direction (hp : ∀ x ∈ S, 0 < coreDist Y x) :
    ContinuousOn (gaussDirection Y) S := by
  have h : ContinuousOn (fun x => (gaussDirection Y x).val) S :=
    (show ContinuousOn (gauss Y) S from fun x hx =>
      (gauss_continuousAt (hp x hx)).continuousWithinAt).congr (fun x hx =>
        gaussDirection_val (hp x hx))
  exact IsInducing.subtypeVal.continuousOn_iff.mpr h

theorem compact_slide (hs : IsCompact S) (hp : ∀ x ∈ S, 0 < coreDist Y x)
    (B : ConvexBody (E n)) (t : ℝ) : IsCompact (slide Y B t S) := by
  let g : E n × E n → U n × E n := fun z => (gaussDirection Y z.1,z.2)
  let f : E n × E n → E n := fun z => z.1+t • z.2
  have hg : ContinuousOn g (S ×ˢ (B : Set (E n))) :=
    ((continuousOn_direction hp).comp (continuous_fst.continuousOn (s := S ×ˢ (B : Set (E n)))) fun _ h => h.1).prodMk
      continuous_snd.continuousOn
  have he : slide Y B t S = f '' ((S ×ˢ (B : Set (E n))) ∩ g ⁻¹' (bundle B)) := by
    ext z
    constructor
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact ⟨(x,y),⟨⟨hx,hy.1⟩,hy⟩,rfl⟩
    · rintro ⟨⟨x,y⟩,⟨h,h'⟩,rfl⟩
      exact ⟨x,h.1,y,h',rfl⟩
  rw [he]
  let T := S ×ˢ (B : Set (E n))
  let : CompactSpace T := isCompact_iff_compactSpace.mp (hs.prod B.isCompact)
  have hk := ((bundle_closed B).preimage hg.domRestrict).isCompact.image
    (show Continuous (Subtype.val : T → E n × E n) from continuous_subtype_val)
  change IsCompact (Subtype.val '' ((Subtype.val : T → E n × E n) ⁻¹' (g ⁻¹' bundle B))) at hk
  rw [Subtype.image_preimage_coe] at hk
  exact hk.image (show Continuous f by unfold f; fun_prop)

omit [NeZero n] in
private theorem dist_parallel (A B : ConvexBody (E n)) :
    A ≤ B + (dist A B) • unitBall n := by
  apply le_iff_forall_innerSupportFun_sphere_le.mpr
  intro u
  rw [innerSupportFun_add,innerSupportFun_smul dist_nonneg,innerSupportFun_unitBall,
    mem_sphere_zero_iff_norm.mp u.property,mul_one]
  linarith only [le_trans (le_abs_self _) (abs_innerSupportFun_sphere_sub_le_dist A B u)]

private theorem smooth_inside (hs : IsCompact S) (hp : ∀ x ∈ S, 0 < coreDist Y x)
    {O : Set (E n)} (ho : IsOpen O) (h : slide Y B t S ⊆ O) :
    ∃ A : ConvexBody (E n), A.IsC2Plus ∧ summandMap Y (point A) t '' S ⊆ O := by
  let f : E n × E n → E n := fun z => z.1+t • z.2
  let C := S ×ˢ (↑(B+(1:ℝ) • unitBall n) : Set (E n))
  let D := C ∩ f ⁻¹' Oᶜ
  have hd : IsCompact D := (hs.prod (B+(1:ℝ) • unitBall n).isCompact).inter_right
    (ho.isClosed_compl.preimage (by unfold f; fun_prop))
  let u := fun z : E n × E n => gaussDirection Y z.1
  let g := fun z : E n × E n => max (coreDist B z.2)
    |⟪z.2,(u z).val⟫ - B.innerSupportFun (u z).val|
  have hu : ContinuousOn u D :=
    (continuousOn_direction hp).comp continuous_fst.continuousOn fun _ hz => hz.1.1
  have hg : ContinuousOn g D :=
    ((coreDist_continuous B).comp continuous_snd).continuousOn.sup
      ((continuous_snd.continuousOn.inner (continuous_subtype_val.comp_continuousOn hu)).sub
        ((Convex.continuous_innerSupportFun_sphere B).comp_continuousOn hu)).abs
  have hpos (z) (hz : z ∈ D) : 0 < g z := by
    by_contra! hh
    obtain ⟨hd,he⟩ := max_le_iff.mp hh
    have hm : z.2 ∈ B := by
      by_contra hn
      exact (core_pos_iff.mpr hn).not_ge hd
    exact hz.2 (h ⟨z.1,hz.1.1,z.2,⟨hm,sub_eq_zero.mp (abs_nonpos_iff.mp he)⟩,rfl⟩)
  obtain ⟨r,hr,hr'⟩ : ∃ r : ℝ, 0 < r ∧ ∀ z ∈ D, r ≤ g z := by
    rcases D.eq_empty_or_nonempty with hem|hne
    · exact ⟨1,one_pos,by simp [hem]⟩
    obtain ⟨z,hz,hmin⟩ := hd.exists_isMinOn hne hg
    exact ⟨_,hpos z hz,fun _ h' => hmin h'⟩
  obtain ⟨A,hA,hAB⟩ := exists_isC2Plus_dist_lt B (lt_min hr one_pos)
  refine ⟨A,hA,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  let y := point A (gaussDirection Y x).val
  have hy : (gaussDirection Y x,y) ∈ bundle A := supporting hA _
  have h₁ : coreDist B y ≤ dist A B :=
    (mem_parallel_iff dist_nonneg).mp (dist_parallel A B hy.1)
  have h₂ : |⟪y,(gaussDirection Y x).val⟫ - B.innerSupportFun (gaussDirection Y x).val| ≤ dist A B := by
    rw [show ⟪y,(gaussDirection Y x).val⟫ = A.innerSupportFun (gaussDirection Y x).val from hy.2]
    exact abs_innerSupportFun_sphere_sub_le_dist _ _ _
  by_contra hx'
  have hxy : (x,y) ∈ D := ⟨⟨hx,(mem_parallel_iff zero_le_one).mpr
    (h₁.trans (lt_min_iff.mp hAB).2.le)⟩,hx'⟩
  exact (lt_min_iff.mp hAB).1.not_ge ((hr' (x,y) hxy).trans (max_le h₁ h₂))

theorem volume_slide (hs : IsCompact S) (hp : ∀ x ∈ S, 0 < coreDist Y x)
    (B : ConvexBody (E n)) (ht : 0 ≤ t) :
    volume S ≤ volume (slide Y B t S) := by
  by_contra! h
  obtain ⟨O,hsub,ho,hlt⟩ := (slide Y B t S).exists_isOpen_lt_of_lt _ h
  obtain ⟨A,hA,ha⟩ := smooth_inside hs hp ho hsub
  exact hlt.not_ge ((volume_smooth hA ht hs.measurableSet hp).trans (measure_mono ha))

end Dar.Boundary.Face
