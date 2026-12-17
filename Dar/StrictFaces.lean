module

public import Dar.PrismContacts
public import Mathlib.Analysis.Convex.Strict

@[expose] public section

/-!
# Flat faces of a minimizing pair

In a normalized minimum below one, the intersection is strictly smaller
than either of its parents in volume. Some supporting plane of the first
contact family therefore passes through a point of the intersection in
the interior of the second body. The same exposed face must meet a plane
of the second family. These two points are distinct, and the segment
between them is in the boundary of both the intersection and the first
body.
-/

open MeasureTheory Set Metric Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Dar
open Competitor Prism

variable {n : ℕ} {K L C : ConvexBody (E n)} {μ ν : Measure (U n)}
  {P : Bodies n} {w : ℝ}

private theorem not_interior_of_support {x : E n} (u : U n)
    (he : ⟪x, u.val⟫ = h K u) : x ∉ interior (K : Set (E n)) := by
  intro hx
  let f := fun t : ℝ => x + t • u.val
  have h0 : f 0 ∈ interior (K : Set (E n)) := by simpa [f] using hx
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hh : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ (K : Set (E n)) :=
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (mem_interior_iff_mem_nhds.mp h0)
  obtain ⟨t,ht,hp⟩ := (hh.and self_mem_nhdsWithin).exists
  have ht' := ConvexBody.inner_le_innerSupportFun u.val (show f t ∈ K from ht)
  change ⟪x + t • u.val, u.val⟫ ≤ h K u at ht'
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp u.property, one_pow, mul_one, he] at ht'
  exact (not_lt_of_ge ht') (lt_add_of_pos_right _ (show 0 < t from hp))

/-- At least one plane from the first family meets the interior of the
other body. Otherwise that interior is contained in the intersection. -/
theorem exists_interior_contact (hn : 0 < n) (hc : Contacts K L C μ ν)
    (hi : (C : Set (E n)) = (K : Set (E n)) ∩ (L : Set (E n)))
    (hl : 1 < volume.real (L : Set (E n))) :
    ∃ x ∈ C, x ∈ interior (L : Set (E n)) ∧ ∃ u ∈ μ.support, ⟪x,u.val⟫ = h K u := by
  have hs : (C : Set (E n)) ⊆ L := hi.subset.trans inter_subset_right
  have h0 : (0 : E n) ∈ interior (L : Set (E n)) := interior_mono hs hc.inside
  by_contra! hfail
  have hi' : interior (L : Set (E n)) ⊆ interior (C : Set (E n)) := by
    apply L.convex.interior.isPreconnected.subset_of_closure_inter_subset
      isOpen_interior ⟨0, h0, hc.inside⟩
    rintro x ⟨hx,hxL⟩
    have hxC : x ∈ C := closure_minimal interior_subset C.isClosed hx
    have hstrict : x ∈ interior (envelope K μ) := by
      apply interior_envelope
      intro v hv
      have hxK : x ∈ K := (show x ∈ (K : Set (E n)) ∩ (L : Set (E n)) from hi ▸ hxC).1
      exact lt_of_le_of_ne (ConvexBody.inner_le_innerSupportFun _ hxK)
        (hfail x hxC hxL v hv)
    rw [← envelope_inter hn hc hi, interior_inter]
    exact ⟨hstrict,hxL⟩
  have hsub : (L : Set (E n)) ⊆ C := by
    have hh := closure_minimal (hi'.trans interior_subset) C.isClosed
    rwa [L.convex.closure_interior_eq_closure_of_nonempty_interior ⟨0,h0⟩,
      L.isClosed.closure_eq] at hh
  exact hl.not_ge ((measureReal_mono hsub C.isCompact.measure_lt_top.ne).trans_eq hc.unit)

/-- The first summand and the intersection share a nondegenerate
support segment with one endpoint in the interior of the other body. -/
theorem shared_support_segment (hn : 0 < n) (hc : Contacts K L C μ ν)
    (hi : (C : Set (E n)) = (K : Set (E n)) ∩ (L : Set (E n)))
    (hl : 1 < volume.real (L : Set (E n))) (hf : ∀ u, FaceContact C L ν u) :
    ∃ u ∈ μ.support, ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ x ∈ interior (L : Set (E n)) ∧
      ⟪x,u.val⟫ = h K u ∧ ⟪y,u.val⟫ = h K u := by
  obtain ⟨x,hx,hxL,u,hu,he⟩ := exists_interior_contact hn hc hi hl
  obtain ⟨y,hy,hyu,v,_,hyv⟩ := hf u
  have hne : x ≠ y := by
    rintro rfl
    exact not_interior_of_support v hyv hxL
  have hyK : y ∈ K := (show y ∈ (K : Set (E n)) ∩ (L : Set (E n)) from hi ▸ hy).1
  refine ⟨u,hu,x,hx,y,hy,hne,hxL,he,le_antisymm (ConvexBody.inner_le_innerSupportFun _ hyK) ?_⟩
  rw [hyu, ← he]
  exact ConvexBody.inner_le_innerSupportFun _ hx

private theorem not_strict_pair (hn : 0 < n) (hc : Contacts K L C μ ν)
    (hi : (C : Set (E n)) = (K : Set (E n)) ∩ (L : Set (E n)))
    (hl : 1 < volume.real (L : Set (E n))) (hf : ∀ u, FaceContact C L ν u) :
    ¬ StrictConvex ℝ (K : Set (E n)) ∧ ¬ StrictConvex ℝ (C : Set (E n)) := by
  obtain ⟨u,_,x,hx,y,hy,hne,_,he,he'⟩ := shared_support_segment hn hc hi hl hf
  have hsub : (C : Set (E n)) ⊆ K := hi.subset.trans inter_subset_left
  have hm : (1/2 : ℝ) • x + (1/2 : ℝ) • y ∉ interior (K : Set (E n)) := by
    apply not_interior_of_support u
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he, he']
    ring
  have ha : (0 : ℝ) < 1/2 := by norm_num
  have hb : (1/2 : ℝ) + 1/2 = 1 := by norm_num
  exact ⟨fun hs => hm (hs (hsub hx) (hsub hy) hne ha ha hb),
    fun hs => hm (interior_mono hsub (hs hx hy hne ha ha hb))⟩

/-- Below one neither summand nor its maximizing intersection is strictly convex. -/
theorem Competitor.Position.not_strict (pos : Position P K L C)
    (hn : 0 < n) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w n P) (hd : (model.data w).D n < 1) :
    ¬ StrictConvex ℝ (K : Set (E n)) ∧ ¬ StrictConvex ℝ (L : Set (E n)) ∧
      ¬ StrictConvex ℝ (C : Set (E n)) := by
  obtain ⟨μ,ν,hc,hc'⟩ := pos.contacts hn
  obtain ⟨hk,hl⟩ := pos.strict_volumes hn model hw hw' hp hd
  rw [← pos.left] at hk
  rw [← pos.right] at hl
  have hf := all_faces_contact hn hw hw' hp hd pos hc
  obtain ⟨hK,hC⟩ := not_strict_pair hn hc pos.inter hl fun u => (hf u).2
  have hL := (not_strict_pair hn hc' (pos.inter.trans (inter_comm _ _)) hk fun u => (hf u).1).1
  exact ⟨hK,hL,hC⟩

/-- The conclusion for the two original bodies in product coordinates. -/
theorem Bodies.not_strict (P : Bodies n) (hn : 0 < n) (hw : 1/2 < w) (hw' : w < 1)
    (hp : (model.data w).Minimizer w n P) (hd : (model.data w).D n < 1) :
    ¬ StrictConvex ℝ P.K ∧ ¬ StrictConvex ℝ P.L := by
  obtain ⟨K,L,C,pos⟩ := P.position hn hp.normalized
  obtain ⟨hk,hl,_⟩ := pos.not_strict hn hw hw' hp hd
  obtain ⟨a,b,ha,hb⟩ := pos.translates
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  rw [ha] at hk
  rw [hb] at hl
  exact ⟨fun h => hk ((h.vadd a).linear_image e.toLinearEquiv.toLinearMap e.isOpenMap),
    fun h => hl ((h.vadd b).linear_image e.toLinearEquiv.toLinearMap e.isOpenMap)⟩

end Dar
