module

public import Dar.Components
public import Dar.PrismContacts
import PaperLib.Geometry.Convex.PolarSection

@[expose] public section

/-!
# Connectedness of the complementary set of normals

First take the exposed faces of the intersection over the connected
strict superlevel set for the other body. Then take all supporting normals
of the first body along the closure of those faces. The compact incidence
relations preserve connectedness in both steps. Finally every remaining
direction is joined to this set by the separating directions of one point.
-/

open Convex MeasureTheory Set Metric Filter
open scoped Pointwise RealInnerProductSpace Topology

namespace Dar.Components

open Competitor

/-- A compact relation with connected nonempty fibers over a connected
set has connected image there, even when the base set is not closed. -/
private theorem connected_image {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [T2Space A] {s : Set A} (hs : IsConnected s) (R : A → Set B)
    (hg : IsCompact {p : A × B | p.1 ∈ closure s ∧ p.2 ∈ R p.1})
    (hf : ∀ a ∈ s, IsConnected (R a)) : IsConnected {b | ∃ a ∈ s, b ∈ R a} := by
  let P (t : Set B) := {a | a ∈ closure s ∧ (R a ∩ t).Nonempty}
  have hp (t : Set B) (ht : IsClosed t) : IsClosed (P t) := by
    have he : P t = Prod.fst '' ({p : A × B | p.1 ∈ closure s ∧ p.2 ∈ R p.1} ∩
        Prod.snd ⁻¹' t) := by
      ext a
      constructor
      · rintro ⟨ha,b,hb,hbt⟩
        exact ⟨(a,b),⟨⟨ha,hb⟩,hbt⟩,rfl⟩
      · rintro ⟨⟨a,b⟩,⟨⟨ha,hb⟩,hbt⟩,rfl⟩
        exact ⟨ha,b,hb,hbt⟩
    rw [he]
    exact ((hg.inter_right (ht.preimage continuous_snd)).image continuous_fst).isClosed
  constructor
  · obtain ⟨a,ha⟩ := hs.nonempty
    obtain ⟨b,hb⟩ := (hf a ha).nonempty
    exact ⟨b,a,ha,hb⟩
  apply isPreconnected_closed_iff.mpr
  rintro t t' ht ht' hsub ⟨b,⟨a,ha,hb⟩,hbt⟩ ⟨b',⟨a',ha',hb'⟩,hbt'⟩
  have hcover : s ⊆ P t ∪ P t' := by
    intro x hx
    obtain ⟨y,hy⟩ := (hf x hx).nonempty
    rcases hsub ⟨x,hx,hy⟩ with h | h
    · exact Or.inl ⟨subset_closure hx,y,hy,h⟩
    · exact Or.inr ⟨subset_closure hx,y,hy,h⟩
  obtain ⟨x,hx,⟨_,h₁⟩,_,h₂⟩ := isPreconnected_closed_iff.mp hs.isPreconnected
    (P t) (P t') (hp _ ht) (hp _ ht') hcover ⟨a,ha,subset_closure ha,b,hb,hbt⟩
      ⟨a',ha',subset_closure ha',b',hb',hbt'⟩
  obtain ⟨y,hy,hy'⟩ := isPreconnected_closed_iff.mp (hf x hx).isPreconnected t t' ht ht'
    (fun _ h => hsub ⟨x,hx,h⟩) h₁ h₂
  exact ⟨y,⟨x,hx,hy⟩,hy'⟩

variable {n : ℕ} {K L C : ConvexBody (E n)} {μ ν : Measure (U n)} {β : ℝ}

/-- Positivity forces the normalized weak separating cone to miss
the origin. This also covers the normal cone at a boundary point. -/
theorem preconnected_weak_cone (hk : (0 : E n) ∈ interior (K : Set (E n))) (x : E n) :
    IsPreconnected {u : U n | h K u ≤ ⟪x,u.val⟫} := by
  let A := {v : E n | K.innerSupportFun v ≤ ⟪x,v⟫ ∧ 0 < ⟪x,v⟫}
  have hA : Convex ℝ A := by
    rintro v ⟨hv,hv'⟩ w ⟨hw,hw'⟩ a b ha hb hab
    constructor
    · apply ConvexBody.innerSupportFun_le_iff.mpr
      intro y hy
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right]
      exact add_le_add (mul_le_mul_of_nonneg_left ((K.inner_le_innerSupportFun _ hy).trans hv) ha)
        (mul_le_mul_of_nonneg_left ((K.inner_le_innerSupportFun _ hy).trans hw) hb)
    · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      rcases ha.eq_or_lt with h0 | hpos
      · subst a
        simp only [zero_add] at hab
        simpa [hab] using hw'
      exact add_pos_of_pos_of_nonneg (mul_pos hpos hv') (mul_nonneg hb hw'.le)
  have hn (v : A) : v.val ≠ 0 := by
    intro he
    have hv := v.property.2
    simp [he] at hv
  let p : A → U n := fun v => ⟨NormedSpace.normalize v.val,
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (hn v))⟩
  have hp : Continuous p :=
    Continuous.subtype_mk
      ((continuous_subtype_val.norm.inv₀ (fun v => norm_ne_zero_iff.mpr (hn v))).smul
        continuous_subtype_val) _
  have hr : Set.range p = {u : U n | h K u ≤ ⟪x,u.val⟫} := by
    ext u
    constructor
    · rintro ⟨v,rfl⟩
      have hi : 0 ≤ ‖v.val‖⁻¹ := by positivity
      change K.innerSupportFun (‖v.val‖⁻¹ • v.val) ≤ ⟪x,‖v.val‖⁻¹ • v.val⟫
      rw [K.innerSupportFun_smul_of_nonneg _ hi, real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left v.property.1 hi
    · intro hu
      have hnorm := mem_sphere_zero_iff_norm.mp u.property
      have hp : 0 < h K u := (ConvexBody.innerSupportFun_pos_iff hk).mpr
        (fun he => by simp [he] at hnorm)
      exact ⟨⟨u.val,hu,hp.trans_le hu⟩, Subtype.ext
        (NormedSpace.normalize_eq_self_of_norm_eq_one hnorm)⟩
  let : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp hA.isPreconnected
  rw [← hr]
  exact isPreconnected_range hp

/-- The union of the exposed faces over a connected set of directions. -/
theorem connected_faces (C : ConvexBody (E n)) {V : Set (U n)} (hv : IsConnected V) :
    IsConnected {x : E n | ∃ u ∈ V, x ∈ C ∧ ⟪x,u.val⟫ = h C u} := by
  apply connected_image hv (fun u => {x : E n | x ∈ C ∧ ⟪x,u.val⟫ = h C u})
  · have hcl : IsClosed {p : U n × E n | ⟪p.2,p.1.val⟫ = h C p.1} :=
      isClosed_eq (continuous_snd.inner (continuous_subtype_val.comp continuous_fst))
        ((continuous_innerSupportFun_sphere C).comp continuous_fst)
    exact ((isClosed_closure.isCompact.prod C.isCompact).inter_right hcl).of_isClosed_subset
      (isClosed_closure.preimage continuous_fst |>.inter
        ((C.isClosed.preimage continuous_snd).inter hcl)) (fun _ hp =>
          ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩)
  intro u _
  refine ⟨C.exists_mem_inner_eq_innerSupportFun u.val, Convex.isPreconnected ?_⟩
  rintro x ⟨hx,he⟩ y ⟨hy,hf⟩ a b ha hb hab
  refine ⟨C.convex hx hy ha hb hab, ?_⟩
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he, hf, ← add_mul, hab, one_mul]

private theorem normals_compact (K : ConvexBody (E n)) {X : Set (E n)}
    (hx : IsCompact X) : IsCompact {u : U n | ∃ x ∈ X, ⟪x,u.val⟫ = h K u} := by
  have he : {u : U n | ∃ x ∈ X, ⟪x,u.val⟫ = h K u} =
      Prod.snd '' ((X ×ˢ (univ : Set (U n))) ∩
        {p : E n × U n | ⟪p.1,p.2.val⟫ = h K p.2}) := by
    ext u
    constructor
    · rintro ⟨x,hx',hu⟩
      exact ⟨(x,u),⟨⟨hx',mem_univ _⟩,hu⟩,rfl⟩
    · rintro ⟨⟨x,v⟩,⟨⟨hx',_⟩,hu⟩,rfl⟩
      exact ⟨x,hx',hu⟩
  rw [he]
  exact ((hx.prod isCompact_univ).inter_right (isClosed_eq
    (continuous_fst.inner (continuous_subtype_val.comp continuous_snd))
    ((continuous_innerSupportFun_sphere K).comp continuous_snd))).image continuous_snd

/-- All normals along a compact connected set of boundary points form
a connected set on the sphere. -/
theorem connected_normals (hk : (0 : E n) ∈ interior (K : Set (E n)))
    {X : Set (E n)} (hx : IsCompact X) (hxc : IsConnected X)
    (hsub : X ⊆ (K : Set (E n))) (hn : ∀ x ∈ X, ∃ u : U n, ⟪x,u.val⟫ = h K u) :
    IsConnected {u : U n | ∃ x ∈ X, ⟪x,u.val⟫ = h K u} := by
  apply connected_image hxc (fun x => {u : U n | ⟪x,u.val⟫ = h K u})
  · rw [hx.isClosed.closure_eq]
    have hcl : IsClosed {p : E n × U n | ⟪p.1,p.2.val⟫ = h K p.2} :=
      isClosed_eq (continuous_fst.inner (continuous_subtype_val.comp continuous_snd))
        ((continuous_innerSupportFun_sphere K).comp continuous_snd)
    exact (hx.prod (isCompact_univ (X := U n))).of_isClosed_subset
      ((hx.isClosed.preimage continuous_fst).inter hcl) (fun _ hp => ⟨hp.1,mem_univ _⟩)
  intro x hx'
  refine ⟨hn x hx', ?_⟩
  have he : {u : U n | ⟪x,u.val⟫ = h K u} = {u : U n | h K u ≤ ⟪x,u.val⟫} := by
    ext u
    exact ⟨fun h => Eq.ge h, fun h => le_antisymm (K.inner_le_innerSupportFun _ (hsub hx')) h⟩
  rw [he]
  exact preconnected_weak_cone hk x

/-- If the support of L exceeds that of C, the entire exposed face
of C is on the boundary of the retained contact halfspaces. -/
private theorem outside_envelope (hn : 0 < n) (hc : Contacts K L C μ ν)
    (hi : (C : Set (E n)) = (K : Set (E n)) ∩ (L : Set (E n)))
    {x : E n} {u : U n} (hu : h C u < h L u) (hx : x ∈ C)
    (he : ⟪x,u.val⟫ = h C u) : x ∉ interior (Prism.envelope K μ) := by
  intro hxi
  obtain ⟨y,hy,hey⟩ := L.exists_mem_inner_eq_innerSupportFun u.val
  have hxL : x ∈ L := (hi.subset hx).2
  let f := fun t : ℝ => (1-t) • x + t • y
  have hf : Continuous f :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hf₀ : f 0 ∈ interior (Prism.envelope K μ) := by simpa [f] using hxi
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ Prism.envelope K μ :=
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (mem_interior_iff_mem_nhds.mp hf₀)
  obtain ⟨t,ht,ht₀,ht₁⟩ := (hnear.and (show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 1
    from Ioo_mem_nhdsGT zero_lt_one)).exists
  have htC : f t ∈ C := (Prism.envelope_inter hn hc hi).subset
    ⟨ht,L.convex hxL hy (sub_nonneg.mpr ht₁.le) ht₀.le (sub_add_cancel _ _)⟩
  have hle : ⟪(1-t) • x + t • y,u.val⟫ ≤ h C u := C.inner_le_innerSupportFun _ htC
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he, hey] at hle
  change (1-t) * h C u + t * h L u ≤ h C u at hle
  linarith only [hle,mul_lt_mul_of_pos_left hu ht₀]

/-- The connected family of supporting normals of K contains the
support of its contact measure. The density comparison is used only
through the inclusion of this support in the closure of the set for L. -/
theorem connected_contact_set (hn : 0 < n) (hc : Contacts K L C μ ν)
    (hi : (C : Set (E n)) = (K : Set (E n)) ∩ (L : Set (E n)))
    (hv : IsConnected {u : U n | h C u < h L u})
    (hs : μ.support ⊆ closure {u : U n | h C u < h L u}) :
    ∃ H : Set (U n), IsCompact H ∧ IsConnected H ∧ μ.support ⊆ H ∧ EqOn (h K) (h C) H := by
  let V := {u : U n | h C u < h L u}
  let Y := {x : E n | ∃ u ∈ V, x ∈ C ∧ ⟪x,u.val⟫ = h C u}
  let X := closure Y
  let H := {u : U n | ∃ x ∈ X, ⟪x,u.val⟫ = h K u}
  have hcK : (C : Set (E n)) ⊆ K := hi.subset.trans inter_subset_left
  have hxC : X ⊆ (C : Set (E n)) :=
    closure_minimal (by rintro _ ⟨_,_,h,_⟩; exact h) C.isClosed
  have hx : IsCompact X := C.isCompact.of_isClosed_subset isClosed_closure hxC
  have hxc : IsConnected X := (connected_faces C hv).closure
  have hxK : X ⊆ (K : Set (E n)) := hxC.trans hcK
  have hex (x : E n) (hx' : x ∈ X) : ∃ u : U n, ⟪x,u.val⟫ = h K u := by
    have hsub : X ⊆ (interior (Prism.envelope K μ))ᶜ := by
      apply closure_minimal _ isOpen_interior.isClosed_compl
      rintro z ⟨v,hv',hz,he⟩
      exact outside_envelope hn hc hi hv' hz he
    by_contra! hfail
    exact hsub hx' (Prism.interior_envelope (fun v _ =>
      lt_of_le_of_ne (K.inner_le_innerSupportFun _ (hxK hx')) (hfail v)))
  refine ⟨H,normals_compact K hx,connected_normals (interior_mono hcK hc.inside)
    hx hxc hxK hex,?_,?_⟩
  · have hclosed := (normals_compact C hx).isClosed
    have hcover : V ⊆ {u : U n | ∃ x ∈ X, ⟪x,u.val⟫ = h C u} := by
      intro u hu
      obtain ⟨x,hx',he⟩ := C.exists_mem_inner_eq_innerSupportFun u.val
      exact ⟨x,subset_closure ⟨u,hu,hx',he⟩,he⟩
    intro u hu
    obtain ⟨x,hx',he⟩ := closure_minimal hcover hclosed (hs hu)
    have he' : h C u = h K u := Measure.support_subset_of_isClosed
      (isClosed_eq (continuous_innerSupportFun_sphere C) (continuous_innerSupportFun_sphere K))
        hc.left hu
    exact ⟨x,hx',he.trans he'⟩
  · rintro u ⟨x,hx',he⟩
    exact le_antisymm (he.symm.le.trans (C.inner_le_innerSupportFun _ (hxC hx')))
      (ConvexBody.innerSupportFun_le_iff.mpr fun _ hz => K.inner_le_innerSupportFun _ (hcK hz))

/-- Each remaining direction lies in the weak separating cone of a
point βx with x in the intersection. The face contact at x places
another direction of that cone in the connected contact set. -/
theorem complement_connected (hn : 0 < n) (hc : Contacts K L C μ ν)
    (hi : (C : Set (E n)) = (K : Set (E n)) ∩ (L : Set (E n)))
    (hv : IsConnected {u : U n | h C u < h L u})
    (hs : μ.support ⊆ closure {u : U n | h C u < h L u})
    (hf : ∀ u : U n, Prism.FaceContact C K μ u) (hb : 1 ≤ β) :
    IsConnected {u : U n | h K u ≤ β * h C u} := by
  obtain ⟨H,_,hH,hμ,he⟩ := connected_contact_set hn hc hi hv hs
  obtain ⟨a,ha⟩ := hH.nonempty
  have hk : (0 : E n) ∈ interior (K : Set (E n)) :=
    interior_mono (hi.subset.trans inter_subset_left) hc.inside
  have hpos (u : U n) : 0 ≤ h K u := by
    simpa [h] using K.inner_le_innerSupportFun u.val (interior_subset hk)
  have hsub : H ⊆ {u : U n | h K u ≤ β * h C u} := by
    intro u hu
    change h K u ≤ β * h C u
    rw [← he hu]
    exact le_mul_of_one_le_left (hpos u) hb
  refine ⟨⟨a,hsub ha⟩,isPreconnected_of_forall a ?_⟩
  intro u hu
  obtain ⟨x,hx,hxu,v,hv',hxv⟩ := hf u
  let F := {w : U n | h K w ≤ ⟪β • x,w.val⟫}
  have huF : u ∈ F := by
    change h K u ≤ ⟪β • x,u.val⟫
    rw [real_inner_smul_left,hxu]
    exact hu
  have hvF : v ∈ F := by
    change h K v ≤ ⟪β • x,v.val⟫
    rw [real_inner_smul_left,hxv]
    exact le_mul_of_one_le_left (hpos v) hb
  have hF : F ⊆ {u : U n | h K u ≤ β * h C u} := by
    intro w hw
    refine (show h K w ≤ ⟪β • x,w.val⟫ from hw).trans ?_
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (C.inner_le_innerSupportFun _ hx) (zero_le_one.trans hb)
  exact ⟨H ∪ F,union_subset hsub hF,Or.inl ha,Or.inr huF,
    hH.isPreconnected.union v (hμ hv') hvF (preconnected_weak_cone hk (β • x))⟩

end Dar.Components
