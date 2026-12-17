module

public import Dar.FaceNull
public import Dar.CapCluster
public import Mathlib.Analysis.Convex.Intrinsic

@[expose] public section

/-!
# Countably many transverse sections

A countable collection of linear maps contains a map restricting to
an isomorphism on the direction space of each affine hull. A countable
collection of levels then suffices to select a relative interior point
of every nonempty face.
-/

open TopologicalSpace Set ConvexBody Filter Topology MeasureTheory
open scoped RealInnerProductSpace Pointwise NNReal ENNReal
namespace Dar.Boundary.Face
open Competitor

variable {n : ℕ} {Y : ConvexBody (E n)} {S : Set (E n)} {u : U n}

theorem exists_transverse (W : Submodule ℝ (E n)) (d : ℕ) (hd : Module.finrank ℝ W = d) :
    ∃ i : ℕ, Function.Bijective ((denseSeq (E n →L[ℝ] E d) i).comp W.subtypeL) := by
  let e : W ≃ₗᵢ[ℝ] E d := ((stdOrthonormalBasis ℝ W).reindex (finCongr hd)).repr
  let T := e.toContinuousLinearEquiv.toContinuousLinearMap.comp W.orthogonalProjectionOnto
  let g := fun A : E n →L[ℝ] E d => A.comp W.subtypeL
  have hg : Continuous g := by unfold g; fun_prop
  have hT : Function.Injective (g T) := by
    intro x y he
    change e (W.orthogonalProjectionOnto x.val) = e (W.orthogonalProjectionOnto y.val) at he
    simpa using e.injective he
  obtain ⟨i,hi⟩ := (denseRange_denseSeq _).exists_mem_open
    (ContinuousLinearMap.isOpen_injective.preimage hg) ⟨T,hT⟩
  refine ⟨i,hi,?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (g (denseSeq _ i)).toLinearMap) (by rw [hd,finrank_euclideanSpace_fin])).mp
  exact hi

theorem exists_section_level {d : ℕ} (hS : S.Nonempty) (hc : Convex ℝ S)
    {T : E n →L[ℝ] E d}
    (ht : Function.Bijective (T.comp (affineSpan ℝ S).direction.subtypeL)) :
    ∃ j : ℕ, ∃ y ∈ intrinsicInterior ℝ S, T y = denseSeq (E d) j ∧
      ∀ z ∈ S, T z = denseSeq (E d) j → z = y := by
  obtain ⟨_,h⟩ := hS.intrinsicInterior hc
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
  obtain ⟨j,y,hy,hy'⟩ := (denseRange_denseSeq _).exists_mem_open
    (ho _ isOpen_interior) (Set.Nonempty.image f ⟨p,hp⟩)
  refine ⟨j,y.val,mem_intrinsicInterior.mpr ⟨y,hy,rfl⟩,hy',?_⟩
  intro z hz he'
  let z' : affineSpan ℝ S := ⟨z,subset_affineSpan _ _ hz⟩
  exact congrArg Subtype.val (hi (a₁ := z') (a₂ := y) (he'.trans hy'.symm))

/-- An empty section is assigned the whole body, so that the family
is indexed independently of the body. -/
noncomputable def sectionBody (Y : ConvexBody (E n)) {d : ℕ} (T : E n →L[ℝ] E d)
    (q : E d) : ConvexBody (E n) := by
  classical
  by_cases h : ((Y : Set (E n)) ∩ {x | T x = q}).Nonempty
  · exact ⟨_,Y.convex.inter ((convex_singleton q).linear_preimage T.toLinearMap),
      Y.isCompact.inter_right (isClosed_eq T.continuous continuous_const),h⟩
  · exact Y

theorem sectionBody_eq {d : ℕ} {T : E n →L[ℝ] E d} {q : E d}
    (h : ((Y : Set (E n)) ∩ {x | T x = q}).Nonempty) :
    (sectionBody Y T q : Set (E n)) = (Y : Set (E n)) ∩ {x | T x = q} := by
  rw [sectionBody,dite_eq_left h]
  rfl

theorem sectionBody_le (Y : ConvexBody (E n)) {d : ℕ} (T : E n →L[ℝ] E d) (q : E d) :
    sectionBody Y T q ≤ Y := by
  unfold sectionBody
  split
  · exact inter_subset_left
  · exact le_rfl

noncomputable def transverse (Y : ConvexBody (E n)) (d i j : ℕ) : ConvexBody (E n) :=
  sectionBody Y (denseSeq (E n →L[ℝ] E d) i) (denseSeq (E d) j)

theorem convex_exposed (Y : ConvexBody (E n)) (u : U n) :
    Convex ℝ (exposed Y u) := by
  intro y hy z hz a b ha hb he
  refine ⟨Y.convex hy.1 hz.1 ha hb he,?_⟩
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,hy.2,hz.2,
    ← add_mul,he,one_mul]

theorem transverse_point {x : E n} (hx : x ∈ exposed Y u) :
    ∃ d i j : ℕ, h Y u = h (transverse Y d i j) u ∧ u ∉ multiple (transverse Y d i j) ∧
      ∀ y, (u,y) ∈ bundle (transverse Y d i j) → y ∈ intrinsicInterior ℝ (exposed Y u) := by
  let W := (affineSpan ℝ (exposed Y u)).direction
  let d := Module.finrank ℝ W
  obtain ⟨i,hi⟩ := exists_transverse W d rfl
  let T := denseSeq (E n →L[ℝ] E d) i
  obtain ⟨j,y,hy,hy',huniq⟩ := exists_section_level (T := T) ⟨x,hx⟩ (convex_exposed Y u) hi
  have hyY := intrinsicInterior_subset hy
  let B := transverse Y d i j
  have he : (B : Set (E n)) = (Y : Set (E n)) ∩ {z | T z = denseSeq (E d) j} :=
    sectionBody_eq ⟨y,hyY.1,hy'⟩
  have hyB : y ∈ (B : Set (E n)) := by rw [he]; exact ⟨hyY.1,hy'⟩
  have hB : B ≤ Y := sectionBody_le _ _ _
  have hh : h Y u = h B u := by
    refine le_antisymm ?_ (le_iff_forall_innerSupportFun_sphere_le.mp hB u)
    exact hyY.2 ▸ B.inner_le_innerSupportFun u.val hyB
  have hu (z) (hz : (u,z) ∈ bundle B) : z = y := by
    have hzB : z ∈ (B : Set (E n)) := hz.1
    rw [he] at hzB
    exact huniq _ ⟨hzB.1,hz.2.trans hh.symm⟩ hzB.2
  refine ⟨d,i,j,hh,?_,fun z hz => (hu z hz).symm ▸ hy⟩
  rintro ⟨z,w,hz,hw,hzw⟩
  exact (dist_pos.mp hzw) ((hu _ hz).trans (hu _ hw).symm)

theorem intrinsic_of_sections {x : E n} (hx : x ∈ exposed Y u)
    (he : ∀ d i j : ℕ, (u,x) ∉ endpoint Y (transverse Y d i j)) :
    x ∈ intrinsicInterior ℝ (exposed Y u) := by
  obtain ⟨d,i,j,hh,hu,hr⟩ := transverse_point hx
  have h : (u,x) ∈ between Y (transverse Y d i j) := by
    by_contra hb
    exact he d i j ⟨hh,hu,hb⟩
  obtain ⟨y,z,hy,hz,hseg⟩ := h
  exact (convex_exposed Y u).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
    (hr _ hy) (subset_intrinsicClosure (show z ∈ exposed Y u from hz)) hseg

end Dar.Boundary.Face
