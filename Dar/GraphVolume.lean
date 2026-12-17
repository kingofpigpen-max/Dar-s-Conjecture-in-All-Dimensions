module

public import Dar.GraphProfile

@[expose] public section

/-!
# Change of variables for projected contact points

Over a fixed admissible section, each projected normal determines
a single point. Its horizontal coordinates carry the normal measure
weighted by the vertical component of the unit normal.
-/

open Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary.Chart
open Competitor

variable {n j : ℕ} {F : Frame n j} {K L Y : ConvexBody (E n)}
  {s δ : ℝ} {A D : Set (U n)} {η : Measure (U n)}
  {f : U n × (ℝ × F.Vᗮ) → ℝ} {u : U n} {x : ℝ × F.Vᗮ}

theorem Frame.measurable_graphPoint (F : Frame n j) (K L : ConvexBody (E n)) (x : ℝ × F.Vᗮ) :
    Measurable (fun u => F.graphPoint K L u x) :=
  (project F.vertical).continuous.measurable.comp (F.part.continuous.measurable.comp
    ((F.measurable_locate (blend K L x.1)).comp (measurable_id.prodMk measurable_const)))

theorem Frame.section_singleton (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (hi : InjOn F.index (exposed (K+L) u)) (hp : 0 < ⟪u.val,F.axis.val⟫)
    (hx : x ∈ F.domain K L u) :
    exposed (F.sectionAt K L x) (F.direction u) = {F.sectionPoint K L u x} :=
  (Frame.active_domain hs hk hp hx).1.singleton (Frame.point_exposed hi hx)
    (Frame.inj_blend hi (Frame.mem_domain.mp hx).1)

theorem Frame.section_bundle (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (hi : InjOn F.index (exposed (K+L) u)) (hp : 0 < ⟪u.val,F.axis.val⟫)
    (hx : x ∈ F.domain K L u) :
    (F.direction u,F.sectionPoint K L u x) ∈ bundle (F.sectionAt K L x) :=
  (Frame.active_domain hs hk hp hx).1.bundle (Frame.point_exposed hi hx)

theorem Frame.section_regular (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (hp : 0 < ⟪u.val,F.axis.val⟫) (hx : x ∈ F.domain K L u) :
    Regular (F.sectionAt K L x) :=
  (Frame.active_domain hs hk hp hx).1.regular
    (mul_pos (sub_pos.mpr (Frame.mem_domain.mp hx).1.2) hs)
    (blend_parallel hs hk (Frame.mem_domain.mp hx).1 L)

theorem Frame.match_graph [NeZero j] {v : U n}
    (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (_hu : InjOn F.index (exposed (K+L) u)) (hv : InjOn F.index (exposed (K+L) v))
    (_hpu : 0 < ⟪u.val,F.axis.val⟫) (hpv : 0 < ⟪v.val,F.axis.val⟫)
    (_hx : x ∈ F.domain K L u) (hy : x ∈ F.domain K L v) :
    F.graphPoint K L v x - F.graphPoint K L u x ∈ F.sectionBase K L u x ∧
    F.sectionHeight K L u x (F.graphPoint K L v x - F.graphPoint K L u x) =
      ⟪(F.direction u).val,F.sectionPoint K L u x - F.sectionPoint K L v x⟫ /
      ⟪(F.direction u).val,F.vertical.val⟫ ∧
    F.sectionTilt K L u x (F.graphPoint K L v x - F.graphPoint K L u x) =
      slope F.vertical (F.direction v) - slope F.vertical (F.direction u) := by
  have hq := Frame.section_bundle hs hk hv hpv hy
  have hi := (Frame.active_domain hs hk hpv hy).1.body_full
  have hr := Frame.section_regular hs hk hpv hy
  have he : F.graphPoint K L v x - F.graphPoint K L u x + project F.vertical
      (F.sectionPoint K L u x) = project F.vertical (F.sectionPoint K L v x) :=
    sub_add_cancel _ _
  rw [sectionBase,shadow,mem_ofPred_eq,sectionHeight,height,sectionTilt,tilt,he,
    roof_eq hq (F.direction_pos hpv).2,hr.normal_eq hi hq]
  exact ⟨⟨_,hq.1,rfl⟩,rfl,rfl⟩

namespace Site

theorem continuous_graphPoint (h : Site F K L A δ) (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (hd : D ⊆ A) (hx : ∀ u ∈ D, x ∈ F.domain K L u) :
    ContinuousOn (fun u => F.graphPoint K L u x) D := by
  apply (project F.vertical).continuous.comp_continuousOn
    (f := fun u => F.sectionPoint K L u x)
  have hc : IsCompact (bundle (F.sectionAt K L x)) :=
    (isCompact_univ.prod (F.sectionAt K L x).isCompact).of_isClosed_subset
      (bundle_closed _) fun _ hz => ⟨mem_univ _,hz.1⟩
  have hdir : ContinuousOn F.direction D :=
    F.continuousOn_direction.mono fun u hu => (F.direction_pos (h.positive u (hd hu))).1
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_isClosed]
  intro B hB
  let Q := Prod.fst '' (bundle (F.sectionAt K L x) ∩ Prod.snd ⁻¹' B)
  have hQ : IsClosed Q := ((hc.inter_right (hB.preimage continuous_snd)).image continuous_fst).isClosed
  have he : D.domRestrict (fun u => F.sectionPoint K L u x) ⁻¹' B =
      D.domRestrict F.direction ⁻¹' Q := by
    ext u
    have h' := Frame.section_singleton hs hk (h.transverse _ (hd u.property))
      (h.positive _ (hd u.property)) (hx _ u.property)
    constructor
    · intro hb
      exact ⟨(_,F.sectionPoint K L u.val x),
        ⟨Frame.section_bundle hs hk (h.transverse _ (hd u.property))
          (h.positive _ (hd u.property)) (hx _ u.property),hb⟩,rfl⟩
    rintro ⟨⟨v,z⟩,⟨hz,hb⟩,he⟩
    change v = F.direction u.val at he
    subst v
    have hz' : z ∈ exposed (F.sectionAt K L x) (F.direction u.val) := hz
    rw [h',mem_singleton_iff] at hz'
    subst z
    exact hb
  rw [he]
  exact hQ.preimage hdir.domRestrict

theorem graphPoint_inj (h : Site F K L A δ) (hs : 0 < s) (hk : K = Y+s • unitBall n)
    (hd : D ⊆ A) (hx : ∀ u ∈ D, x ∈ F.domain K L u) :
    InjOn (fun u => F.graphPoint K L u x) D := by
  intro u hu v hv he
  have hu' := Frame.section_bundle hs hk (h.transverse _ (hd hu)) (h.positive _ (hd hu)) (hx _ hu)
  have hv' := Frame.section_bundle hs hk (h.transverse _ (hd hv)) (h.positive _ (hd hv)) (hx _ hv)
  have hr := Frame.section_regular hs hk (h.positive _ (hd hu)) (hx _ hu)
  have he' : F.sectionPoint K L u x = F.sectionPoint K L v x := by
    rw [← roof_eq hu' (F.direction_pos (h.positive _ (hd hu))).2,
      ← roof_eq hv' (F.direction_pos (h.positive _ (hd hv))).2]
    exact congrArg (roof F.vertical (F.sectionAt K L x)) he
  rw [he'] at hu'
  exact h.proj (hd hu) (hd hv) (hr hu' hv')

variable [NeZero j]

theorem volume_graphPoint (h : Site F K L A δ) (hj : 2 ≤ j)
    (hs : 0 < s) (hk : K = Y+s • unitBall n) (hf : Law F K L A η 0 f)
    (hm : MeasurableSet D) (hd : D ⊆ A) (hx : ∀ u ∈ D, x ∈ F.domain K L u) :
    volume ((fun u => F.graphPoint K L u x) '' D) =
      ∫⁻ u in D, F.weight f x.1 (u,x.2) ∂η := by
  obtain h₀ | ⟨v,hv⟩ := D.eq_empty_or_nonempty
  · simp [h₀]
  have hi := (Frame.active_domain hs hk (h.positive _ (hd hv)) (hx _ hv)).1.body_full
  have hr := Frame.section_regular hs hk (h.positive _ (hd hv)) (hx _ hv)
  have hm' := (h.subset hm hd).image
  have hp : ∀ u ∈ F.direction '' D, 0 < ⟪u.val,F.vertical.val⟫ := by
    rintro _ ⟨u,hu,rfl⟩
    exact (F.direction_pos (h.positive _ (hd hu))).2
  have h₀ (B : ConvexBody (E j)) : B + (0 : ℝ) • unitBall j = B := by
    apply SetLike.coe_injective
    rw [coe_add,coe_smul,zero_smul_set (unitBall j).nonempty,add_zero]
  have hrep : D ⊆ F.reaches (blend K L x.1) x.2 :=
    fun u hu => (Frame.active_domain hs hk (h.positive _ (hd hu)) (hx _ hu)).2
  have he : patch (F.sectionAt K L x) (F.direction '' D) =
      (fun u => F.sectionPoint K L u x) '' D := by
    ext z
    constructor
    · rintro ⟨_,⟨u,hu,rfl⟩,hz⟩
      change z ∈ exposed (F.sectionAt K L x) (F.direction u) at hz
      rw [Frame.section_singleton hs hk (h.transverse _ (hd hu))
        (h.positive _ (hd hu)) (hx _ hu),mem_singleton_iff] at hz
      exact ⟨u,hu,hz.symm⟩
    rintro ⟨u,hu,rfl⟩
    exact ⟨_,⟨u,hu,rfl⟩,Frame.section_bundle hs hk (h.transverse _ (hd hu))
      (h.positive _ (hd hu)) (hx _ hu)⟩
  have hq := h.mass_rect hf (a := x.1) (q := x.2) hm hd hx
  rw [h₀,Frame.represented,inter_eq_self_of_subset_left hrep] at hq
  change mass (F.sectionAt K L x) F.vertical (F.direction '' D) = _ at hq
  rw [mass_eq_volume hj hr hi hm' hp,(upper_patch _ hp).volume_prism (hr.measurable_patch hi hm'),
    he,image_image] at hq
  exact hq

end Site
end Dar.Boundary.Chart
