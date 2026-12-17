module

public import Dar.SiteIndex

@[expose] public section

open Set MeasureTheory ConvexBody Filter Topology TopologicalSpace Module
open scoped Pointwise RealInnerProductSpace

namespace Dar.Boundary.Chart
open Competitor

variable {n j d : ℕ} {K L Y : ConvexBody (E n)} {u : U n}

/-!
# Regions with a fixed frame

A transverse projection has full-dimensional image on the face.
Choose one of countably many interior points to specify a section,
and bound the vertical component of the normal away from zero.
-/

theorem full_projection {S : Set (E n)} (hs : S.Nonempty) (hc : Convex ℝ S)
    {V : Submodule ℝ (E n)}
    (ht : Function.Bijective (V.orthogonalProjectionOnto.comp (affineSpan ℝ S).direction.subtypeL)) :
    InjOn V.orthogonalProjectionOnto S ∧ (interior (V.orthogonalProjectionOnto '' S)).Nonempty := by
  let T := V.orthogonalProjectionOnto
  obtain ⟨_,h⟩ := hs.intrinsicInterior hc
  obtain ⟨p,hp,rfl⟩ := mem_intrinsicInterior.mp h
  let : Nonempty (affineSpan ℝ S) := ⟨p⟩
  let e := (AffineIsometryEquiv.vaddConst ℝ p).symm.toHomeomorph
  let g := T.comp (affineSpan ℝ S).direction.subtypeL
  let f := fun x : affineSpan ℝ S => T x.val
  have he : f = (fun x => x + T p.val) ∘ g ∘ e := by
    funext x
    change T x.val = T (x.val - p.val) + T p.val
    rw [map_sub,sub_add_cancel]
  have ho : IsOpenMap f := by
    rw [he]
    exact (isOpenMap_add_right _).comp ((g.isOpenMap ht.2).comp e.isOpenMap)
  have hi : Function.Injective f := by
    rw [he]
    exact (add_left_injective _).comp (ht.1.comp e.injective)
  constructor
  · intro x hx y hy hxy
    exact congrArg Subtype.val
      (hi (a₁ := ⟨x,subset_affineSpan _ _ hx⟩) (a₂ := ⟨y,subset_affineSpan _ _ hy⟩) hxy)
  have hsub : f '' interior (Subtype.val ⁻¹' S) ⊆ T '' S := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x.val,show x ∈ Subtype.val ⁻¹' S from interior_subset hx,rfl⟩
  exact ⟨_,interior_maximal hsub (ho _ isOpen_interior) ⟨p,hp,rfl⟩⟩

variable {η : Measure (U n)} {P : U n → Prop} {s : ℝ}

def SiteLaw (η : Measure (U n)) (K L : ConvexBody (E n)) (P : U n → Prop) :=
  ∀ {j : ℕ} [NeZero j], 2 ≤ j → ∀ (F : Frame n j) {A : Set (U n)} {δ : ℝ},
    Site F K L A δ → (∀ u ∈ A, (interior (F.foot (K+L) u)).Nonempty) →
      ∀ᵐ u ∂η, u ∈ A → P u

theorem SiteLaw.frame [NeZero j] (h : SiteLaw η K L P) (hj : 2 ≤ j)
    (hs : 0 < s) (he : K+L = Y+s • unitBall n) (F : Frame n j) :
    ∀ᵐ u ∂η, 0 < ⟪u.val,F.axis.val⟫ →
      Function.Bijective (F.index.comp (affineSpan ℝ (exposed (K+L) u)).direction.subtypeL) →
      P u := by
  let r := fun i : ℕ => 1 / ((i:ℝ)+1)
  let t := denseSeq (↥F.Vᗮ)
  let A (i l : ℕ) := F.region (K+L) (t i) ∩ {u : U n | r l ≤ ⟪u.val,F.axis.val⟫}
  have hm : ∀ᵐ u ∂η, ∀ i l, u ∈ A i l → P u := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro l
    have ha : Site F K L (A i l) (r l) := by
      refine ⟨(F.measurable_region _ _).inter ?_,by unfold r; positivity,fun _ hu => hu.2,
        (Frame.region_inj hs he F (t i)).mono inter_subset_left,fun _ hu => hu.1.2.1⟩
      exact (isClosed_le continuous_const (by fun_prop :
        Continuous fun u : U n => ⟪u.val,F.axis.val⟫)).measurableSet
    exact h hj F ha (fun _ hu => ⟨_,hu.1.2.2⟩)
  filter_upwards [hm] with u hu hp hi
  have hh : (exposed (K+L) u).Nonempty := (K+L).exists_mem_inner_eq_innerSupportFun u.val
  obtain ⟨h₁,h₂⟩ := full_projection hh (Face.convex_exposed _ _) hi
  obtain ⟨i,hi⟩ := (denseRange_denseSeq _).exists_mem_open isOpen_interior h₂
  obtain ⟨l,hl⟩ := exists_nat_one_div_lt hp
  exact hu i l ⟨⟨hp,h₁,hi⟩,hl.le⟩

end Dar.Boundary.Chart
