module

public import Dar.RollingNormal

@[expose] public section

/-!
# The part of the normal bundle inherited from one summand

A point on both boundaries with a normal in the strict contact set
has two distinct supporting normals to the intersection. The set of
such points is null for boundary area, and so is its image under
parallel displacement along the normal of a body with a ball summand.
-/

open MeasureTheory Set ConvexBody
open scoped RealInnerProductSpace Pointwise ENNReal

namespace Dar.Boundary
open Competitor

variable {n : ℕ} {K L C : ConvexBody (E n)} {t : ℝ} {x : E n} {u : U n}

/-- The set of normals where C has the support of L and strictly
smaller support than K. -/
def sectorL (K L C : ConvexBody (E n)) : Set (U n) :=
  {u | h C u < h K u ∧ h C u = h L u}

theorem measurable_sectorL (K L C : ConvexBody (E n)) : MeasurableSet (sectorL K L C) := by
  have hX (D : ConvexBody (E n)) : Continuous (h D) :=
    Convex.continuous_innerSupportFun_sphere D
  exact (isOpen_lt (hX C) (hX K)).measurableSet.inter (isClosed_eq (hX C) (hX L)).measurableSet

/-- A point of the parallel body lies in this patch if its original
point was in the interior of K. -/
def patch (K : ConvexBody (E n)) (t : ℝ) : Set (U n × E n) :=
  {z | z.2 - t • z.1.val ∈ interior (K : Set (E n))}

theorem measurable_patch (K : ConvexBody (E n)) (t : ℝ) : MeasurableSet (patch K t) :=
  (isOpen_interior.preimage (show Continuous (fun z : U n × E n => z.2 - t • z.1.val)
    by fun_prop)).measurableSet

theorem sector_bundle (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (hu : u ∈ sectorL K L C) (hx : (u,x) ∈ bundle C) : (u,x) ∈ bundle L :=
  ⟨(hi.subset hx.1).2,hx.2.trans hu.2⟩

theorem patch_bundle (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (hx : x ∈ interior (K : Set (E n))) (hy : (u,x) ∈ bundle L) :
    (u,x) ∈ bundle C ∧ u ∈ sectorL K L C := by
  have hm : x ∈ C := hi.symm.subset ⟨interior_subset hx,hy.1⟩
  have h₁ : ⟪x,u.val⟫ = h L u := hy.2
  have he : h C u = h L u := by
    apply le_antisymm
    · exact le_iff_forall_innerSupportFun_sphere_le.mp
        (show C ≤ L from hi.subset.trans inter_subset_right) u
    · rw [←h₁]
      exact C.inner_le_innerSupportFun _ hm
  exact ⟨⟨hm,h₁.trans he.symm⟩,he.trans_lt (h₁.symm.trans_lt (interior_lt_h hx u)),he⟩

theorem from_patch (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L) (ht : 0 ≤ t)
    (hx : (u,x) ∈ bundle (L + t • unitBall n)) (hp : (u,x) ∈ patch K t) :
    (u,x) ∈ bundle (C + t • unitBall n) ∧ u ∈ sectorL K L C := by
  obtain ⟨he,hy⟩ := parallel_point ht hx
  have hy' : nearest L x ∈ interior (K : Set (E n)) := by
    change x - t • u.val ∈ interior (K : Set (E n)) at hp
    rwa [he,add_sub_cancel_right] at hp
  obtain ⟨hc,hu⟩ := patch_bundle hi hy' hy
  exact ⟨by rw [he]; exact parallel_bundle ht hc,hu⟩

variable [NeZero n]

/-- Points of the overlap of the two boundaries which carry a strict
contact normal of L. -/
def seam (K L C : ConvexBody (E n)) : Set (E n) :=
  {x | x ∈ frontier (K : Set (E n)) ∧ x ∈ frontier (L : Set (E n)) ∧
    normal L x ∈ sectorL K L C}

omit [NeZero n] in
private theorem inherit_normal {Y : ConvexBody (E n)} (hsub : C ≤ Y)
    (hx : x ∈ C) (hu : Y.IsOuterNormal x u.val) : C.IsOuterNormal x u.val := by
  apply isOuterNormal_iff.mpr
  refine ⟨⟨subset_closure hx,fun h => hu.mem_frontier.2 (interior_mono hsub h)⟩,
    hu.norm_eq_one,?_⟩
  exact fun _ hy => hu.inner_le (hsub hy)

theorem seam_null (hn : 2 ≤ n) (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (hC : (interior (C : Set (E n))).Nonempty) : μHE[n-1] (seam K L C) = 0 := by
  have hK : C ≤ K := hi.subset.trans inter_subset_left
  have hL : C ≤ L := hi.subset.trans inter_subset_right
  have hk := hC.mono (interior_mono hK)
  have hl := hC.mono (interior_mono hL)
  have ht : ∀ᵐ x ∂(μHE[n-1] : Measure (E n)), x ∈ frontier (C : Set (E n)) →
      ∃! u : U n, C.IsOuterNormal x u.val :=
    (ae_restrict_iff' isClosed_frontier.measurableSet).mp (ae_unique hn hC)
  have hz : ∀ᵐ x ∂(μHE[n-1] : Measure (E n)), x ∉ seam K L C := by
    filter_upwards [ht] with x hx
    rintro ⟨hxk,hxl,hu⟩
    have hm : x ∈ C := hi.symm.subset
      ⟨K.isClosed.frontier_subset hxk,L.isClosed.frontier_subset hxl⟩
    have h₁ := inherit_normal (u := normal K x) hK hm (normal_spec hk hxk)
    have h₂ := inherit_normal (u := normal L x) hL hm (normal_spec hl hxl)
    have he := (hx h₁.mem_frontier).unique h₁ h₂
    have h₃ : (normal L x,x) ∈ bundle K := he ▸ mem_bundle_iff.mpr (normal_spec hk hxk)
    have h₄ : (normal L x,x) ∈ bundle C := mem_bundle_iff.mpr h₂
    exact hu.1.ne (h₄.2.symm.trans h₃.2)
  simpa only [ae_iff, not_not, ofPred_mem_eq] using hz

theorem offset_seam_null (hn : 2 ≤ n) (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (hC : (interior (C : Set (E n))).Nonempty)
    (hb : ∃ (s : ℝ) (Y : ConvexBody (E n)), 0 < s ∧ L = Y + s • unitBall n) (t : ℝ) :
    μHE[n-1] (offset L t '' seam K L C) = 0 := by
  obtain ⟨s,Y,hs,he⟩ := hb
  have hl := hC.mono (interior_mono (hi.subset.trans inter_subset_right))
  have hsub : seam K L C ⊆ frontier (L : Set (E n)) := fun _ hx => hx.2.1
  have h := ((offset_lipschitz hl hs he t).mono hsub).euclideanHausdorffMeasure_image_le (n-1)
  rw [seam_null hn hi hC,mul_zero] at h
  exact nonpos_iff_eq_zero.mp h

theorem from_sector (hi : (C : Set (E n)) = (K : Set (E n)) ∩ L)
    (hL : (interior (L : Set (E n))).Nonempty)
    (hb : ∃ (s : ℝ) (Y : ConvexBody (E n)), 0 < s ∧ L = Y + s • unitBall n)
    (ht : 0 ≤ t) (hx : (u,x) ∈ bundle (C + t • unitBall n)) (hu : u ∈ sectorL K L C)
    (he : x ∉ offset L t '' seam K L C) :
    (u,x) ∈ bundle (L + t • unitBall n) ∧ (u,x) ∈ patch K t := by
  obtain ⟨h₁,h₂⟩ := parallel_point ht hx
  have hl := sector_bundle hi hu h₂
  refine ⟨by rw [h₁]; exact parallel_bundle ht hl,?_⟩
  change x - t • u.val ∈ interior (K : Set (E n))
  rw [h₁, add_sub_cancel_right]
  by_contra hm
  have hxy : nearest C x ∈ frontier (K : Set (E n)) :=
    ⟨subset_closure (hi.subset h₂.1).1,hm⟩
  have hn := normal_eq_of_bundle hL hb hl
  apply he
  refine ⟨nearest C x,⟨hxy,(mem_bundle_iff.mp hl).mem_frontier,hn.symm ▸ hu⟩,?_⟩
  rw [offset, hn]
  exact h₁.symm

end Dar.Boundary
